"""Compare a complete --strong export with signed subgraph containment.

This checker reads just the public catalogue, the census totals and the export.
It imports no code from the classifier. Permutations always act simultaneously
on sources and recipients. Extra edges of either sign are allowed.
"""
import argparse
import csv
from collections import Counter
from functools import cache
from itertools import groupby, permutations, product
from math import factorial, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_rows(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def placements(patterns, n):
    result = set()
    for rows in patterns:
        for mapping in permutations(range(n), len(rows)):
            positive = negative = 0
            for target, row in enumerate(rows):
                for source, sign in enumerate(row):
                    if source == target:
                        continue
                    arc = 1 << (6 * mapping[source] + mapping[target])
                    if sign == "+":
                        positive |= arc
                    elif sign == "-":
                        negative |= arc
            result.add((positive, negative))
    return sorted(result)


def compatible_rows(patterns, n):
    copies = placements(patterns, n)
    all_copies = (1 << len(copies)) - 1
    tables = []
    for source in range(n):
        positive_needed = [0] * n
        negative_needed = [0] * n
        for k, (positive, negative) in enumerate(copies):
            bit = 1 << k
            for target in range(n):
                arc = 1 << (6 * source + target)
                if positive & arc:
                    positive_needed[target] |= bit
                if negative & arc:
                    negative_needed[target] |= bit
        table = {}
        for support in range(1 << n):
            if support & (1 << source):
                continue
            neg = support
            while True:
                allowed = all_copies
                for j in range(n):
                    if not (support ^ neg) & (1 << j):
                        allowed &= ~positive_needed[j]
                    if not neg & (1 << j):
                        allowed &= ~negative_needed[j]
                table[support, neg] = allowed
                if neg == 0:
                    break
                neg = (neg - 1) & support
        tables.append(table)
    return all_copies, tables


def cycle_violations(n):
    # Every simple directed cycle starts at its least vertex exactly once.
    result = []
    for length in range(2, n + 1):
        for order in permutations(range(n), length):
            if order[0] == min(order):
                result.append(sum(1 << (6 * i + j)
                                  for i, j in zip(order, order[1:] + order[:1])))
    return result


@cache
def row_relabelling(order):
    return [sum(1 << j for j, old in enumerate(order) if mask & (1 << old))
            for mask in range(1 << len(order))]


def reaches_all(rows):
    current = 1
    while True:
        reached = current
        for i, row in enumerate(rows):
            if current & (1 << i):
                reached |= row
        if reached == current:
            return reached == (1 << len(rows)) - 1
        current = reached


def canonical_orbit(n, g, neg):
    rows = [(g >> (6*i)) & 63 for i in range(n)]
    negative = [(neg >> (6*i)) & 63 for i in range(n)]
    if any(row >> n or row & (1 << i) for i, row in enumerate(rows)):
        raise ValueError(f"Off-diagonal support outside its domain at {(n, g, neg)}")
    columns = [sum(1 << j for j, row in enumerate(rows) if row & (1 << i))
               for i in range(n)]
    if not reaches_all(rows) or not reaches_all(columns):
        raise ValueError(f"Disconnected strong-export record {(n, g, neg)}")
    signatures = [(rows[i].bit_count(), negative[i].bit_count(), columns[i].bit_count(),
                   sum((row >> i) & 1 for row in negative)) for i in range(n)]
    vertices = sorted(range(n), key=signatures.__getitem__)
    groups = [tuple(items) for _, items in groupby(vertices, key=signatures.__getitem__)]
    # Sign-preserving isomorphisms preserve the four degree counts. Trying
    # every order within each tie therefore gives a canonical signed matrix.
    best = None
    ties = 0
    for parts in product(*(permutations(group) for group in groups)):
        order = sum(parts, ())
        rename = row_relabelling(order)
        key = 0
        for vertex in order:
            key = (key << 12) | (rename[rows[vertex]] << 6) | rename[negative[vertex]]
        if best is None or key < best:
            best, ties = key, 1
        elif key == best:
            ties += 1
    return best, factorial(n) // ties


def partitions(n):
    """Block sizes for every set partition of n labelled vertices, with multiplicity."""
    if n == 0:
        yield ()
        return
    for blocks in partitions(n-1):
        yield (*blocks, 1)
        for i, size in enumerate(blocks):
            yield (*blocks[:i], size+1, *blocks[i+1:])


@cache
def condensation_count(sizes):
    if not sizes:
        return 1
    # Inclusion-exclusion over the nonempty set of condensation sources.
    # From a chosen source to any other block, each arc has three choices.
    result = 0
    for mask in range(1, 1 << len(sizes)):
        rest = tuple(size for i, size in enumerate(sizes) if not mask & (1 << i))
        free_arcs = (sum(sizes) - sum(rest)) * sum(rest)
        sign = 1 if mask.bit_count() % 2 else -1
        result += sign * 3**free_arcs * condensation_count(rest)
    return result


def independent_strong_counts(path):
    totals = {int(r["n"]): int(r["labelled"]) for r in read_rows(path)}
    strong = {}
    for n in range(1, 7):
        reducible = sum(condensation_count(tuple(sorted(blocks))) * prod(strong[k] for k in blocks)
                        for blocks in partitions(n) if len(blocks) > 1)
        strong[n] = totals[n] - reducible
    return strong


def check_export(export, cycle_counts=None):
    patterns = [row["recipient_rows"].split("/")
                for row in read_rows(HERE / "minimal-obstructions.tsv")]
    tables = {n: compatible_rows(patterns, n) for n in range(1, 7)}
    cycles = {n: cycle_violations(n) for n in range(1, 7)}
    expected = Counter()
    for row in read_rows(HERE / "census.tsv"):
        n = int(row["n"])
        if n == int(row["largest_scc"]):
            expected[n, int(row["certificate_mask"])] += int(row["unlabelled"])
    seen = set()
    counts = Counter()
    labelled = Counter()
    for row in read_rows(export):
        n = int(row["n"])
        g, neg = (int(row[k], 16) for k in ("support_hex", "negative_hex"))
        verdict = int(row["certificate_mask"])
        key = n, g, neg
        if not 1 <= n <= 6 or g < 0 or neg < 0 or g >> (6*n) or neg & ~g:
            raise ValueError(f"Malformed record {key}")
        canon, weight = canonical_orbit(n, g, neg)
        if (n, canon) in seen:
            raise ValueError(f"Repeated signed isomorphism class at {key}")
        seen.add((n, canon))
        labelled[n] += weight
        active = [c for c in cycles[n] if c & g == c]
        if any((c & neg).bit_count() != 1 for c in active):
            raise ValueError(f"Cycle-admissibility failure at {key}")
        allowed, rows = tables[n]
        for i, table in enumerate(rows):
            # An invalid diagonal or endpoint outside the host fails the lookup.
            allowed &= table[(g >> (6*i)) & 63, (neg >> (6*i)) & 63]
        if verdict == 0 or bool(allowed) != (verdict != 8) or (verdict != 8 and verdict & 8):
            raise ValueError(f"Signed catalogue and certificate mask disagree at {key}")
        counts[n, verdict] += 1
    if counts != expected:
        raise ValueError("The export and published strong-component counts differ.")
    if cycle_counts and labelled != independent_strong_counts(cycle_counts):
        raise ValueError("Strong orbit sizes disagree with the independent labelled totals.")
    for n in range(1, 7):
        total = sum(v for (m, _), v in counts.items() if m == n)
        print(f"n={n}: {total} orbits, {labelled[n]} labellings, "
              f"{total - counts[n, 8]} orbits contain a catalogue entry")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--cycle-counts", type=Path, help="TSV output from census_cycle_check.cs")
    args = parser.parse_args()
    check_export(args.export, args.cycle_counts)
