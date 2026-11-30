"""Verify independently variable interaction magnitudes in a single recipient row."""
import argparse
import csv
from functools import lru_cache, reduce
import gzip
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path

from check_scoped_portfolios import pattern_from_masks


HERE = Path(__file__).resolve().parent
HEADER = ["support_hex", "negative_hex", "recipient", "weights"]
# Fingerprint of the sorted 233 canonical mask pairs remaining at the 447 checkpoint.
FRONTIER = "c944f5029f4d8c8c45213179d18b503cfac1fad1b37a6fd4e0eb3dc4f965ccd1"


def dot(left, right):
    return sum(a*b for a,b in zip(left,right))


def primitive(vector):
    divisor = reduce(gcd, vector, 0)
    return tuple(value//divisor for value in vector)


@lru_cache(maxsize=50000)
def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * value * det(tuple(line[:j]+line[j+1:] for line in rows[1:]))
               for j,value in enumerate(rows[0]) if value)


def determinant_form(matrix, dimension):
    """Expand exactly by multilinearity in the sole parameter-dependent row."""
    intercept = tuple(tuple(entry[0] for entry in row) for row in matrix)
    varying = [i for i,row in enumerate(matrix) if any(any(entry[1:]) for entry in row)]
    if not varying:
        return (det(intercept),)+(0,)*dimension
    if len(varying) > 1:
        raise ValueError("Multiple parameter-dependent determinant rows")
    i = varying[0]
    slopes = []
    for parameter in range(1,dimension+1):
        row = tuple(entry[parameter] for entry in matrix[i])
        slopes.append(det(intercept[:i]+(row,)+intercept[i+1:]))
    return (det(intercept),*slopes)


@lru_cache(maxsize=8000)
def extreme_rays(resident_cuts,units):
    """Extreme rays of the homogenized pointed cone in dimension d+1."""
    d = len(units)-1
    facets = units+resident_cuts
    generators = set()
    for active in combinations(facets,d):
        v = tuple((-1)**j*det(tuple(row[:j]+row[j+1:] for row in active))
                  for j in range(d+1))
        if not any(v):
            continue
        if min(v) < 0:
            v = tuple(-a for a in v)
        if min(v) >= 0 and all(dot(v,row) >= 0 for row in resident_cuts):
            generators.add(primitive(v))
    return tuple(sorted(generators))


def coefficient_family(pattern,species):
    rows = pattern.split("/")
    edges = [(i,j) for i,row in enumerate(rows) for j,sign in enumerate(row)
             if i != j and sign != "0" and i == species]
    d = len(edges)
    units = tuple(tuple(int(t==c) for t in range(d+1)) for c in range(d+1))
    # M = -A has diagonal +1. Column zero of each affine form is its intercept.
    sign = {"+":-1, "-":1, "0":0}
    matrix = [[tuple(sign[s]*v for v in units[1+edges.index((i,j)) if (i,j) in edges else 0])
               for j,s in enumerate(row)] for i,row in enumerate(rows)]
    intrinsic = [tuple(map(sum,zip(*row))) for row in matrix]
    return units,matrix,intrinsic


def face(matrix,intrinsic,support,units):
    dimension = len(units)-1
    block = [[matrix[i][j] for j in support] for i in support]
    denom = determinant_form(block,dimension)
    if denom[0] <= 0 or min(denom) < 0:
        raise ValueError("Nonpositive principal determinant possible")
    residents = []
    for t in range(len(support)):
        replaced = [row[:t]+[intrinsic[i]]+row[t+1:] for i,row in zip(support,block)]
        residents.append(determinant_form(replaced,dimension))
    if any(max(row) <= 0 for row in residents):
        return None
    cuts = tuple(sorted({primitive(row) for row in residents if min(row)<0}))
    rays = extreme_rays(cuts,units)
    if (not any(v[0]>0 for v in rays) or
            any(all(dot(v,row)==0 for v in rays) for row in residents)):
        return None
    growth = []
    for i in range(6):
        if i in support:
            growth.append((0,)*(dimension+1))
        else:
            bordered = [row+[intrinsic[j]] for j,row in zip(support,block)]
            bordered.append([matrix[i][j] for j in support]+[intrinsic[i]])
            growth.append(determinant_form(bordered,dimension))
    return rays, growth


def verify_star(pattern,species,weights):
    units,matrix,intrinsic = coefficient_family(pattern,species)
    if len(weights) != 6 or any(len(w)!=len(units) or w[0]<=0 or min(w)<0 for w in weights):
        raise ValueError("Invalid affine-weight coefficients")
    feasible = polarizations = 0
    for mask in range(63):
        support = [i for i in range(6) if mask >> i & 1]
        cell = face(matrix,intrinsic,support,units)
        if cell is None:
            continue
        feasible += 1
        rays,growth = cell
        scores = [tuple(dot(v,row) for row in growth) for v in rays]
        prices = [tuple(dot(v,row) for row in weights) for v in rays]
        for i,v in enumerate(rays):
            # At least one diagonal term has positive homogeneous coordinate.
            if dot(prices[i],scores[i]) < int(v[0]>0):
                raise ValueError(f"Nonpositive diagonal at support {mask}, ray {v}")
            for j in range(i):
                if dot(prices[i],scores[j])+dot(prices[j],scores[i]) < 0:
                    raise ValueError(f"Negative polarization at support {mask}, rays {i},{j}")
        polarizations += len(rays)*(len(rays)+1)//2
    return 63,feasible,polarizations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ledger", type=Path, default=HERE/"star-coefficient-weights.tsv.gz")
    parser.add_argument("--case", help="Check one canonical support_hex:negative_hex pair")
    args = parser.parse_args()
    keys = set()
    jobs = []
    with gzip.open(args.ledger,"rt",encoding="ascii",newline="") as f:
        table = csv.DictReader(f,delimiter="\t")
        if table.fieldnames != HEADER:
            raise ValueError("Unexpected star certificate header")
        for row in table:
            key = int(row["support_hex"],16),int(row["negative_hex"],16)
            species = int(row["recipient"])
            tag = (*key,species)
            if tag in keys or species not in range(6):
                raise ValueError(f"Invalid or duplicate star {tag}")
            keys.add(tag)
            weights = tuple(tuple(map(int,r.split(","))) for r in row["weights"].split("/"))
            jobs.append((key,species,weights))
    patterns = sorted({j[0] for j in jobs})
    fingerprint = sha256("".join(f"{a:x}:{b:x}\n" for a,b in patterns).encode("ascii")).hexdigest()
    if len(patterns)!=233 or fingerprint!=FRONTIER or len(jobs)!=len(patterns)*6:
        raise ValueError("The required signed classes or star choices are missing")
    chosen = None if args.case is None else tuple(int(x,16) for x in args.case.split(":"))
    if chosen is not None and chosen not in patterns:
        raise ValueError("Requested class is absent from the checkpoint")
    total = [0,0,0]
    checked = 0
    for key,i,weights in jobs:
        if chosen is not None and chosen!=key:
            continue
        try:
            stats=verify_star(pattern_from_masks(*key),i,weights)
        except ValueError as exc:
            raise ValueError(f"{key[0]:x}:{key[1]:x} recipient {i}: {exc}") from exc
        total=[x+y for x,y in zip(total,stats)]
        checked += 1
    print(f"Verified {checked} stars and {total[0]:,} proper support tests, including "
          f"{total[1]:,} feasible cells and {total[2]:,} diagonal and mixed inequalities.")


if __name__ == "__main__":
    main()

