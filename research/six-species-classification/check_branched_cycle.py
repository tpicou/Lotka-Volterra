"""Check the four-cycle with a two-edge branch for every permitted sign assignment.

Rows receive interactions from columns. Five reciprocal pairs form a tree. The two optional
arcs 3 -> 2 and 1 -> 6 close a four-cycle and a triangle, respectively. All species indices in the theorem and this file are one-based.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from itertools import product
from pathlib import Path

from anchored_graph import canonical_masks
from classify import components, cycles
from unresolved import recipient_pattern
from classify import RELAYS, MOTIFS

HERE = Path(__file__).resolve().parent
ARCS = ((5, 1), (3, 2), (6, 2), (4, 3), (3, 4), (6, 4),
        (1, 5), (6, 5), (2, 6), (4, 6), (5, 6), (1, 6))
BITS = {edge: 1 << i for i, edge in enumerate(ARCS)}
FIELD = (1 << len(ARCS)) - 1
TREE = ((1, 5), (2, 6), (3, 4), (4, 6), (5, 6))
LOOP = ((2, 6), (6, 4), (4, 3), (3, 2))
BRANCH = ((6, 5), (5, 6), (5, 1), (1, 5))


def mask(arcs):
    return sum(BITS[edge] for edge in arcs)


CYCLES = [mask(((a, b), (b, a))) for a, b in TREE] + [mask(LOOP), mask(((1, 6), (6, 5), (5, 1)))]
REQUIRED = mask(LOOP + BRANCH)
INWARD = mask(((6, 5), (1, 5)))
OUTWARD = mask(((5, 6), (5, 1)))
AT_THREE = mask(((4, 3), (3, 2)))


def obstruction_placements():
    """Embed the relevant established obstruction matrices in the labelled graph."""
    from itertools import permutations
    patterns = [*MOTIFS, *(RELAYS[key] for key in (
        "M1-out2-5-pos", "M1-in2-4-pos", "M3-out1-5-pos", "M3-in1-2-pos",
        "M2-out2-5-pos", "M2-in2-3-pos", "M2-in2-4-pos"))]
    found = set()
    for pattern in patterns:
        rows = pattern.split("/")
        edges = [(j, i, sign) for i,row in enumerate(rows) for j,sign in enumerate(row)
                 if i != j and sign != "0"]
        for vertices in permutations(range(1, 7), len(rows)):
            if all((vertices[j],vertices[i]) in BITS for j,i,_ in edges):
                present = mask((vertices[j],vertices[i]) for j,i,_ in edges)
                negative = mask((vertices[j],vertices[i]) for j,i,sign in edges if sign == "-")
                found.add((present,negative))
    if len(found) != 11:
        raise ValueError("Unexpected list of obstruction placements")
    return sorted(found)


def verdict(present, negative, obstructions):
    if any(present & c == c and (negative & c).bit_count() != 1 for c in CYCLES):
        return "cycle failure"
    if present & BITS[1, 6]:
        if any(present & h == h and negative & h == n for h, n in obstructions):
            return "admissible failure"
    elif (present & REQUIRED == REQUIRED and negative & AT_THREE
          and (negative & mask(BRANCH)) in (INWARD, OUTWARD)):
        return "admissible failure"
    return "permanent"


def expansion(value):
    return sum(1 << (6*(a-1) + b-1) for edge, (a, b) in enumerate(ARCS)
               if value & (1 << edge))


@lru_cache(None)
def block_key(rows):
    return (len(rows), *canonical_masks(rows))


def independent_graph(present):
    """Compute simple cycles and strongly connected blocks from the unsigned graph."""
    rows = recipient_pattern(expansion(present), 0).split("/")
    found = set()
    for path, _ in cycles(rows, range(6)):
        edges = zip(path, path[1:] + path[:1])
        found.add(mask(tuple((a+1, b+1) for a, b in edges)))
    if found != {c for c in CYCLES if present & c == c}:
        raise ValueError("Unexpected simple cycle in the unsigned graph")
    return tuple(components(rows))


def load_flags(path):
    """Keep the strong component keys once, including the positive singleton."""
    with path.open(encoding="utf-8-sig", newline="") as stream:
        return {(int(r["n"]), int(r["support_hex"], 16), int(r["negative_hex"], 16)):
                int(r["certificate_mask"]) for r in csv.DictReader(stream, delimiter="\t")}


def verify(strong):
    # The component census provides an independent verdict for every admissible assignment.
    counts, core_counts = Counter(), Counter()
    expanded = tuple(expansion(i) for i in range(FIELD + 1))
    obstructions = obstruction_placements()
    flags = load_flags(strong)
    for present in range(FIELD + 1):
        blocks = independent_graph(present)
        negative = present
        while True:
            status = verdict(present, negative, obstructions)
            if status != "cycle failure":
                rows = recipient_pattern(expanded[present], expanded[negative]).split("/")
                keys = [block_key(tuple("".join(rows[i][j] for j in block) for i in block))
                        for block in blocks]
                results = [flags[k] for k in keys]
                if any(flag == 0 for flag in results):
                    raise ValueError(f"Unresolved component at {present:x}:{negative:x}")
                if (status == "permanent") != all(flag == 8 for flag in results):
                    raise ValueError(f"Census disagrees at {present:x}:{negative:x}")
            counts[status] += 1
            if not present & BITS[1,6]:
                core_counts[status] += 1
            if negative == 0:
                break
            negative = (negative - 1) & present
    expected = {"permanent": 118243, "cycle failure": 412950, "admissible failure": 248}
    core = {"permanent": 45685, "cycle failure": 131430, "admissible failure": 32}
    if counts != expected or core_counts != core:
        raise ValueError(f"Unexpected totals: {counts}, {core_counts}")
    print(f"Checked all {sum(counts.values()):,} labelled assignments: {dict(counts)}.")
    print(f"With 1 -> 6 absent: {dict(core_counts)}.")
    base = 0x6a190a810
    negative = 0xa0900010
    allowed = set()
    for a,b in product("0+-", repeat=2):
        rows = recipient_pattern(base, negative).split("/")
        rows[4] = rows[4][:3] + a + rows[4][4:]
        rows[5] = b + rows[5][1:]
        if all(signs.count("-") == 1 for _,signs in cycles(rows,range(6))):
            k = canonical_masks(rows)
            if flags[(6,*k)] != 8:
                raise ValueError(f"Unsigned extension lacks a positive certificate: {k}")
            allowed.add((a,b))
    if allowed != set(product("0+", "0-")):
        raise ValueError("The nine-case extension rule failed")
    print("Verified all nine choices for 4 -> 5 and 1 -> 6 with the base signs fixed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strong", type=Path, required=True, help="regenerated strong census export")
    verify(parser.parse_args().strong)
