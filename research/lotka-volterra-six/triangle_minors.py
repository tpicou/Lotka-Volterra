"""Check the principal-minor inequality that excludes three single-replacement saddles.

Rows are recipients. A checked template allows any subset of its interactions to
vanish. Principal minors and bordered minors are polynomials in independent
nonnegative off-diagonal magnitudes after positive normalization of each row.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path


def inequalities(pattern):
    rows = pattern.split("/")
    if len(rows) != 6 or any(len(row) != 6 or row[i] != "-" for i, row in enumerate(rows)):
        raise ValueError("Expected a six-species pattern with negative diagonal.")
    signs = {"-": 1, "+": -1, "0": 0}  # matrix M = -A

    @lru_cache(maxsize=None)
    def minor(row_ids, col_ids):
        poly = Counter()
        for order in permutations(range(len(row_ids))):
            coefficient = 1
            power = 0
            for k, pos in enumerate(order):
                i, j = row_ids[k], col_ids[pos]
                coefficient *= signs[rows[i][j]]
                if coefficient == 0:
                    break
                if i != j:
                    # Two bits per variable. Products of three minors have
                    # degree at most three in each individual matrix entry.
                    power += 1 << (2 * (6*i + j))
                if sum(t > pos for t in order[:k]) % 2:
                    coefficient = -coefficient
            if coefficient:
                poly[power] += coefficient
        return {m: c for m, c in poly.items() if c}

    def accumulate(totals, factors, sign):
        for a, ca in factors[0].items():
            for b, cb in factors[1].items():
                for c, cc in factors[2].items():
                    totals[a+b+c] += sign * ca * cb * cc

    for residents in combinations(range(6), 3):
        varying = tuple(i for i in range(6) if i not in residents)
        diagonals = [minor(residents+(i,), residents+(i,)) for i in varying]
        if any(p.get(0) != 1 or min(p.values()) < 0 for p in diagonals):
            raise ValueError("Principal minor does not have the required sign certificate.")
        for order in (varying, (varying[0], varying[2], varying[1])):
            upper = []
            for i, j in zip(order, order[1:] + order[:1]):
                h = minor(residents+(i,), residents+(j,))
                upper.append({m: c for m, c in h.items() if c > 0})
            f = Counter()
            accumulate(f, diagonals, 1)
            accumulate(f, upper, -1)
            yield residents, order, f[0] == 1 and min(f.values()) >= 0


if __name__ == "__main__":
    directory = Path(__file__).parent
    templates = (directory / "maximal-6.txt").read_text().splitlines()
    if not templates:
        raise ValueError("Empty six-species template list")
    for template in templates:
        for residents, order, passed in inequalities(template):
            if not passed:
                raise ValueError((template, residents, order))
    # The two genuine three-saddle obstructions must escape this exclusion.
    import csv
    with (directory / "new-obstructions-fast.tsv").open() as stream:
        controls = [r["pattern"] for r in csv.DictReader(stream, delimiter="\t")
                    if r["name"] in ("T1", "T2")]
    if len(controls) != 2 or any(all(ok for _, _, ok in inequalities(p)) for p in controls):
        raise ValueError("Genuine triangle controls failed.")
    print(f"Checked all {40*len(templates):,} resident-triple/orientation choices "
          f"on {len(templates)} maximal templates, including arbitrary arc deletions.")
