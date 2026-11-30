"""Verify the signed-path permanence certificates by paths and determinant expansions."""
import argparse
import csv
from itertools import permutations
from pathlib import Path


HERE = Path(__file__).resolve().parent
N = 6
SPECIES = tuple(range(N))
FULL = (1 << N) - 1


def signed_endpoints(support, negative):
    """Return universally reachable endpoints whose nonempty simple paths have one sign."""
    sources = [1 << i for i in SPECIES]
    path_signs = [set() for i in SPECIES]

    def walk(start, current, seen, inhibitors):
        for nxt in SPECIES:
            edge = 1 << (N * current + nxt)
            if not support & edge:
                continue
            count = inhibitors + bool(negative & edge)
            if nxt == start:
                if count != 1:
                    raise ValueError("A simple cycle violates the one-negative-edge condition")
            elif not seen & (1 << nxt):
                sources[nxt] |= 1 << start
                path_signs[nxt].add((-1) ** count)
                walk(start, nxt, seen | (1 << nxt), count)

    diagonal = sum(1 << ((N + 1) * i) for i in SPECIES)
    if not 0 <= support < 1 << (N * N) or negative < 0 or negative & ~support or support & diagonal:
        raise ValueError("Invalid off-diagonal masks")
    for start in SPECIES:
        walk(start, start, 1 << start, 0)
    return [(c, next(iter(path_signs[c]))) for c in SPECIES
            if sources[c] == FULL and len(path_signs[c]) == 1]


def signed_permutations(n):
    for perm in permutations(range(n)):
        inversions = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:])
        yield perm, (-1) ** inversions


PERMUTATIONS = [list(signed_permutations(n)) for n in range(N + 1)]


def check_minors(support, negative, c, orientation):
    """Check the exact signs needed in the proof, directly from the Leibniz formula."""
    matrix = [[1 if i == j or negative & (1 << (N*j+i)) else
               -1 if support & (1 << (N*j+i)) else 0 for j in SPECIES] for i in SPECIES]

    def check_det(rows, cols, sign=1):
        nonzero = False
        for perm, parity in PERMUTATIONS[len(rows)]:
            term = parity * sign
            for i, k in zip(rows, perm):
                term *= matrix[i][cols[k]]
                if not term:
                    break
            if term < 0:
                raise ValueError(f"Unexpected determinant term for rows {rows} and columns {cols}")
            nonzero |= term > 0
        return nonzero

    keep_cols = [j for j in SPECIES if j != c]
    for i in SPECIES:
        keep_rows = [j for j in SPECIES if j != i]
        weight_sign = 1 if i == c else orientation
        if not check_det(keep_rows, keep_cols, weight_sign * (-1) ** (i+c)):
            raise ValueError("An inverse-row weight can vanish")
    for mask in range(FULL + 1):
        rows = [i for i in SPECIES if mask & (1 << i)]
        if not check_det(rows, rows):
            raise ValueError("A principal determinant can vanish")
        if c in rows and mask != FULL:
            strict = False
            for k in SPECIES:
                if k not in rows:
                    cols = [k if j == c else j for j in rows]
                    strict |= check_det(rows, cols, -orientation)
            if not strict:
                raise ValueError("The abundance difference can vanish on a proper face")
        elif c not in rows and orientation < 0:
            # A bordering row and column give the invasion coefficients of c.
            for k in SPECIES:
                if k not in rows:
                    nonzero = check_det(rows + [c], rows + [k])
                    if k == c and not nonzero:
                        raise ValueError("A diagonal invasion coefficient can vanish")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, default=HERE / "resource-rank.tsv")
    args = parser.parse_args()
    with args.table.open(encoding="ascii") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames != ["support_hex", "negative_hex"]:
            raise ValueError("Invalid canonical-pair header")
        cases = [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in reader]
    if not cases or len(cases) != len(set(cases)):
        raise ValueError("Empty or repeated certificate entries")
    for support, negative in cases:
        endpoints = signed_endpoints(support, negative)
        if not endpoints:
            raise ValueError(f"No signed-path endpoint for {support:x}:{negative:x}")
        check_minors(support, negative, *endpoints[0])
    print(f"Verified {len(cases)} signed-path certificates by paths and all face minors.")


if __name__ == "__main__":
    main()
