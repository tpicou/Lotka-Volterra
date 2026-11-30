"""Check rational zero-growth occupation laws on the boundary of two permanent realizations."""
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations
import json
from operator import mul
from pathlib import Path

from anchored_graph import canonical_masks
from witness_faces import determinant, equilibrium


def indices(s):
    return [i for i in range(6) if s >> i & 1]


def check(record):
    a = [list(map(Fraction,row)) for row in record["A"]]
    z = list(map(Fraction,record["positive_equilibrium"]))
    if len(z)!=6 or min(z)<=0 or len(a)!=6 or any(len(r)!=6 or r[i]>=0 for i,r in enumerate(a)):
        raise ValueError("Invalid interaction matrix or reference equilibrium")
    signs = ["".join("+" if v>0 else "-" if v<0 else "0" for v in row) for row in a]
    if canonical_masks(signs) != (int(record["support_hex"],16),int(record["negative_hex"],16)):
        raise ValueError("Pattern does not reproduce the canonical census key")
    for n in range(2,7):
        for cycle in permutations(range(6),n):
            if cycle[0]==min(cycle) and reduce(mul,(a[j][i] for i,j in zip(cycle,cycle[1:]+cycle[:1])),1)>0:
                raise ValueError("Positive directed interaction cycle")
    for n in range(1,7):
        for subset in combinations(range(6),n):
            if (-1)**n*determinant([[a[i][j] for j in subset] for i in subset])<=0:
                raise ValueError("A principal determinant of the negative interaction matrix is nonpositive")
    r = [-sum(v*q for v,q in zip(row,z)) for row in a]
    points = {}
    for s in range(63):
        y,rates = equilibrium(a,r,indices(s))
        if all(y[i]>0 for i in indices(s)):
            points[s] = y,rates
    order = record["strict_gain_order"]
    if len(order)!=len(points) or set(order)!=set(points):
        raise ValueError("Topological order does not cover the feasible proper equilibria")
    predecessors = {s:k for k,s in enumerate(order)}
    edge_count = 0
    for s in order:
        for t in order:
            if s==t:
                continue
            if (all(points[s][1][i]>0 for i in indices(t & ~s))
                    and all(points[t][1][i]<=0 for i in indices(s & ~t))):
                edge_count += 1
                if predecessors[s]>=predecessors[t]:
                    raise ValueError("An actual strict-gain edge violates the supplied order")

    active = record["resident_supports"]
    masses = list(map(Fraction,record["integer_masses"]))
    if (len(active)!=6 or len(set(active))!=6 or not set(active)<=set(points) or len(masses)!=6
            or min(masses)<=0 or any(not s>>5&1 for s in active)):
        raise ValueError("Invalid boundary mass support")
    w = [v/sum(masses) for v in masses]
    for i in range(6):
        mean = sum(v*points[s][0][i] for v,s in zip(w,active))
        growth = sum(v*points[s][1][i] for v,s in zip(w,active))
        if mean!=z[i] or growth!=0:
            raise ValueError("Masses do not realize the full equilibrium mean and zero growth")
    # The rates span the five-dimensional hyperplane with sixth coordinate zero.
    simplex = [[points[s][1][i] for s in active] for i in range(5)] + [[Fraction(1)]*6]
    denom = determinant(simplex)
    if not denom:
        raise ValueError("The six rate vectors are affinely dependent")
    for k in range(5):
        rhs = [Fraction(-int(i==k)) for i in range(6)]
        h = [determinant([row[:j]+[c]+row[j+1:] for row,c in zip(simplex,rhs)])/denom for j in range(6)]
        eps = min([Fraction(1)]+[-v/(2*d) for v,d in zip(w,h) if d<0])
        adjusted = [v+eps*d for v,d in zip(w,h)]
        if min(adjusted)<=0 or sum(adjusted)!=1:
            raise ValueError("The perturbed law does not have positive probability masses")
        rates = [sum(t*points[s][1][i] for t,s in zip(adjusted,active)) for i in range(6)]
        if rates!=[-eps*int(i==k) for i in range(6)]:
            raise ValueError("An axis-specific law has incorrect rates")
    return len(order),edge_count


if __name__=="__main__":
    path = Path(__file__).with_name("global-saturation-control.json")
    controls = json.loads(path.read_text(encoding="ascii"))
    if [(r["support_hex"],r["negative_hex"]) for r in controls] != [
            ("54c4b0220","548010200"),("5cc4b0220","548010200")]:
        raise ValueError("Unexpected global-saturation controls")
    for rec in controls:
        vertices,edges = check(rec)
        print(f"{rec['support_hex']}:{rec['negative_hex']} verified, {vertices} feasible proper supports, "
              f"{edges} ordered strict-gain edges, six exact boundary occupation laws.")
