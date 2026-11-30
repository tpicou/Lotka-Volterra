"""Replay a common positive growth test built from weighted abundance deficits."""
import csv
from functools import lru_cache
from pathlib import Path

from check_scoped_portfolios import pattern_from_masks
from invasion_query import setup
from row_dual import minor_expansion


HERE = Path(__file__).resolve().parent
# At most six output coordinates are projected to two. A gain has degree at
# most 16 in a projected entry and at most 32 in its final cross product.
BITS = 6


@lru_cache(maxsize=60000)
def product(left, right):
    coefficients = {}
    for m, a in left:
        for k, b in right:
            coefficients[m+k] = coefficients.get(m+k, 0) + a*b
    return tuple(sorted((m, a) for m, a in coefficients.items() if a))


def add(left, right):
    coefficients = dict(left)
    for m, a in right:
        coefficients[m] = coefficients.get(m, 0) + a
    return tuple(sorted((m, a) for m, a in coefficients.items() if a))


def negative(poly):
    return tuple((m, -a) for m, a in poly)


def nonnegative(poly):
    return all(a > 0 for _, a in poly)


def negative_part(poly):
    return tuple((m, a) for m, a in poly if a < 0)


def compatible_bounds(lower, upper):
    x, y = lower
    s, t = upper
    # Only x<0 and t<0 can impose competing bounds on the weight ratio.
    for a, b in ((x, t), (negative_part(x), negative_part(t))):
        difference = add(product(y, s), negative(product(a, b)))
        if difference and nonnegative(difference):
            return True
    return False


def feasible(rows):
    """A successful branch proves strict linear feasibility for every realization."""
    if any(all(nonnegative(negative(p)) for p in row) for row in rows):
        return False
    pending = [r for r in sorted(set(rows)) if not all(nonnegative(p) for p in r)]
    if not pending:
        return True
    width = len(pending[0])
    if width == 1:
        return False
    if width == 2:
        lower, upper = [], []
        for x, y in pending:
            if y and nonnegative(y):
                lower.append((x, y))
            elif x and nonnegative(x):
                upper.append((x, y))
            else:
                return False
        return all(compatible_bounds(l, h) for l in lower for h in upper)

    for k in range(width):
        lower, upper, projected = [], [], set()
        for row in pending:
            coefficient = row[k]
            rest = row[:k] + row[k+1:]
            if coefficient and nonnegative(coefficient):
                lower.append((rest, coefficient))
            else:
                # A positive eliminated weight also requires a positive
                # residual in each upper bound. A zero coefficient is a flat row.
                projected.add(rest)
                if coefficient:
                    upper.append((rest, negative(negative_part(coefficient))))
        for rhs, a in upper:
            for lhs, b in lower:
                projected.add(tuple(add(product(a, x), product(b, y))
                                    for x, y in zip(lhs, rhs)))
        if feasible(projected):
            return True
    return False


def certify(pattern, coordinates):
    """Test all proper faces in one gauge; no growth vector or gain is sampled."""
    entries, gains = setup(pattern)
    n = len(entries)
    if not coordinates or len(set(coordinates)) != len(coordinates) or any(
            c < 0 or c >= n for c in coordinates):
        raise ValueError("Invalid output coordinates")
    det = minor_expansion(entries)
    full = (1 << n) - 1

    @lru_cache(None)
    def packed(m):
        return sum(1 << (BITS*i) for i in range(gains) if m >> i & 1)

    @lru_cache(None)
    def row(mask, j):
        indices = tuple(i for i in range(n) if mask >> i & 1)
        position = indices.index(j)
        result = []
        for c in coordinates:
            if c not in indices:
                result.append(())
                continue
            k = indices.index(c)
            cofactor = det(indices[:position] + indices[position+1:],
                           indices[:k] + indices[k+1:])
            result.append(tuple(sorted((packed(m), (-1)**(position+k)*a)
                                       for m, a in cofactor.items())))
        return tuple(result)

    rows = set()
    for support in range(full):
        face = [row(support | (1 << j), j) for j in range(n) if not support >> j & 1]
        active = {r for r in face if any(r)}
        if not active:
            return False
        rows.update(active)
    # Strict positivity of every coordinate of the Lyapunov weight vector.
    for j in range(n):
        r = row(full, j)
        if not any(r):
            return False
        rows.add(r)
    return feasible(rows)


def main():
    with (HERE / "coordinate-deficit-proofs.tsv").open(encoding="ascii") as stream:
        proofs = [(int(r["support_hex"], 16), int(r["negative_hex"], 16),
                   tuple(map(int, r["coordinates"].split(","))))
                  for r in csv.DictReader(stream, delimiter="\t")]
    with (HERE / "coordinate-deficits.tsv").open(encoding="ascii") as stream:
        lookup = [(int(r["support_hex"], 16), int(r["negative_hex"], 16))
                  for r in csv.DictReader(stream, delimiter="\t")]
    if not proofs or lookup != sorted(set(lookup)) or lookup != [r[:2] for r in proofs]:
        raise ValueError("The canonical lookup differs from the proof records")
    for g, b, coordinates in proofs:
        if not certify(pattern_from_masks(g, b), coordinates):
            raise ValueError(f"Failed coordinate proof for {g:x}/{b:x}")
    print(f"Verified global abundance-deficit inequalities for {len(proofs)} sign patterns.")


if __name__ == "__main__":
    main()
