"""Cross-check census.tsv using labelled SCC assembly, direct small enumeration and Burnside."""
import csv
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial
from pathlib import Path

from classify import cycles, positive_block

HERE = Path(__file__).resolve().parent


def read_counts():
    with (HERE / "census.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    counts = {}
    for row in rows:
        n, largest, long_cycle, mask, labelled, unlabelled = map(int, row.values())
        counts[n, largest, long_cycle, mask] = (labelled, unlabelled)
    return counts


def arc_orbits(n, order):
    remaining = {(i, j) for i in range(n) for j in range(n) if i != j}
    count = 0
    while remaining:
        i, j = next(iter(remaining))
        count += 1
        while (i, j) in remaining:
            remaining.remove((i, j))
            i, j = order[i], order[j]
    return count


def brute_force(n):
    """Enumerate every ternary matrix, then every vertex permutation, for n <= 4."""
    edges = [(i, j) for i in range(n) for j in range(n) if i != j]
    orders = list(permutations(range(n)))
    full = ["".join("-" if i == j else "+" for j in range(n)) for i in range(n)]
    cycle_masks = []
    for path, _ in cycles(full, range(n)):
        mask = sum(1 << edges.index((i, j)) for i, j in zip(path, path[1:] + path[:1]))
        cycle_masks.append((mask, len(path)))
    images = [[(1 << k, 1 << edges.index((p[i], p[j]))) for k, (i, j) in enumerate(edges)]
              for p in orders]
    size = 1 << len(edges)
    actions = [[sum(target for source, target in mapping if value & source)
                for value in range(size)] for mapping in images]
    pop = [bin(i).count("1") for i in range(size)]
    labelled = Counter()
    stabilizers = Counter()
    # All negative subsets of each support. This counts all 3^(n*(n-1)) matrices.
    for support in range(size):
        present = [(mask, length) for mask, length in cycle_masks if mask & support == mask]
        cyclic_vertices = set()
        for mask, _ in present:
            vertices = frozenset(i for k, (i, _) in enumerate(edges) if mask & (1 << k))
            cyclic_vertices.add(vertices)
        blocks = [{i} for i in range(n)]
        for group in cyclic_vertices:
            merged = set(group)
            for block in blocks:
                if block & group:
                    merged.update(block)
            blocks = [b for b in blocks if not b & group] + [merged]
        largest = max(map(len, blocks))
        long_cycle = int(any(length > 2 for _, length in present))
        autos = [action for action in actions if action[support] == support]
        negative = support
        while True:
            if all(pop[mask & negative] == 1 for mask, _ in present):
                positive = True
                if largest == 4 and long_cycle:
                    rows = [list(s) for s in full]
                    for k, (i, j) in enumerate(edges):
                        bit = 1 << k
                        rows[j][i] = "-" if bit & negative else "+" if bit & support else "0"
                    positive = positive_block(rows, list(range(n)))["criterion"] != "unresolved"
                key = (n, largest, long_cycle, 8 * int(positive))
                labelled[key] += 1
                stabilizers[key] += sum(action[negative] == negative for action in autos)
            if negative == 0:
                break
            negative = (negative - 1) & support
    return {k: (v, stabilizers[k] // factorial(n)) for k, v in labelled.items()}


@lru_cache(None)
def condensations(sizes):
    """Count weighted acyclic digraphs on the specified distinguishable SCCs."""
    if not sizes:
        return 1
    total = 0
    for sources in range(1, 1 << len(sizes)):
        rest = tuple(s for j, s in enumerate(sizes) if not (sources >> j) & 1)
        exponent = (sum(sizes) - sum(rest)) * sum(rest)
        sign = (-1) ** (len(sizes) - len(rest) - 1)
        total += sign * 3**exponent * condensations(rest)
    return total


def partitions(n):
    """One list of block sizes per set partition of n labelled vertices."""
    if n == 0:
        yield ()
    else:
        for blocks in partitions(n - 1):
            for j in range(len(blocks)):
                yield blocks[:j] + (blocks[j] + 1,) + blocks[j + 1:]
            yield blocks + (1,)


def assemble(counts, n):
    strong = {s: [(l, m, z[0]) for (p, k, l, m), z in counts.items() if p == k == s]
              for s in range(1, n + 1)}
    totals = Counter()
    for sizes in partitions(n):
        for block_data in product(*(strong[s] for s in sizes)):
            long_cycle = max(l for l, _, _ in block_data)
            mask = 8 if all(m == 8 for _, m, _ in block_data) else 0
            weight = condensations(tuple(sorted(sizes)))
            for _, m, labelled in block_data:
                weight *= labelled
                mask |= m & ~8
            totals[n, max(sizes), long_cycle, mask] += weight
    return totals


def main():
    counts = read_counts()
    # Check the claim that every decided admissible failure contains a signed seed.
    containment_bits = 1 | 2 | 4 | 16 | 32
    if any(n == 6 and mask not in (0, 8) and not (mask & containment_bits)
           for n, size, cycle, mask in counts):
        raise ValueError("A six-species failure has no signed containment certificate")
    for n in range(1, 5):
        expected = {key: value for key, value in counts.items() if key[0] == n}
        if brute_force(n) != expected:
            raise ValueError("Direct ternary enumeration failed at n=%d" % n)
    for n in range(1, 7):
        expected = {key: value[0] for key, value in counts.items() if key[0] == n}
        if assemble(counts, n) != expected:
            raise ValueError("Independent SCC assembly failed at n=%d" % n)
    n = 6
    total = sum(3**arc_orbits(n, p) for p in permutations(range(n))) // factorial(n)
    if total != 286181094816:
        raise ValueError("Unrestricted orbit total disagrees")
    labelled = sum(v for (k, _, _, _), (v, _) in counts.items() if k == n)
    unlabelled = sum(v for (k, _, _, _), (_, v) in counts.items() if k == n)
    print("Direct ternary enumeration, n=1..4, agrees in every cell.")
    print("Labelled SCC assembly, n=1..6, agrees in every cell.")
    print("Unrestricted n=6: %d labelled, %d unlabelled." % (3**30, total))
    print("Cycle-admissible n=6: %d labelled, %d unlabelled." % (labelled, unlabelled))


if __name__ == "__main__":
    main()
