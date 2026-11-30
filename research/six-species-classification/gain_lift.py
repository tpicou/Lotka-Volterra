"""Linear outer approximation using positive multiples of the face numerators.

For every b(S,i), lift g^u*b(S,i) for all u of total degree at most d,
creating variables for every required product g^v*x_k. A true realization
assigns the same sign to all positive multiples. UNSAT excludes a cycle.
"""
import argparse
from functools import lru_cache
from itertools import combinations_with_replacement

from invasion_query import polynomials, setup, smt_query


def gain_query(pattern, degree, subpatterns=False):
    if degree < 1:
        raise ValueError("The lift degree must be positive.")
    entries, gains = setup(pattern, subpatterns)
    polys = polynomials(entries)
    multipliers = [()]
    for size in range(1, degree + 1):
        multipliers.extend(combinations_with_replacement(range(gains), size))
    variables = {}

    @lru_cache(maxsize=None)
    def variable(mask, k, multiplier):
        powers = tuple(int((mask >> j) & 1) + multiplier.count(j) for j in range(gains))
        name = "H" + "_".join(map(str, (*powers, k)))
        variables[name] = powers
        return name

    def linear(poly, multiplier):
        terms = []
        for (mask, k), coeff in sorted(poly.items()):
            term = variable(mask, k, multiplier)
            if abs(coeff) != 1:
                term = f"(* {abs(coeff)} {term})"
            terms.append(term if coeff > 0 else f"(- {term})")
        return terms[0] if len(terms) == 1 else "(+ " + " ".join(terms) + ")"

    assertions = []
    for (s, i), poly in polys.items():
        name = f"a{s}_{i}"
        assertions.append(f"(define-fun {name} () Real {linear(poly, ())})")
        if not (any(c < 0 for c in poly.values()) and any(c > 0 for c in poly.values())):
            continue
        for m, multiplier in enumerate(multipliers[1:], 1):
            copy = f"b{s}_{i}_{m}"
            assertions.append(f"(define-fun {copy} () Real {linear(poly, multiplier)})")
            for comparison in (">", "<"):
                same = f"(= ({comparison} {name} 0) ({comparison} {copy} 0))"
                if subpatterns:
                    guard = " ".join(f"on{j}" for j in sorted(set(multiplier)))
                    same = f"(=> (and {guard}) {same})"
                assertions.append(f"(assert {same})")
    declarations = ["(set-logic QF_LRA)"]
    if subpatterns:
        declarations.extend(f"(declare-const on{i} Bool)" for i in range(gains))
    for name, powers in sorted(variables.items()):
        declarations.append(f"(declare-const {name} Real)")
        if subpatterns and any(powers):
            active = " ".join(f"on{j}" for j, power in enumerate(powers) if power)
            declarations.extend([f"(assert (>= {name} 0))",
                                 f"(assert (= (> {name} 0) (and {active})))"])
        else:
            declarations.append(f"(assert (> {name} 0))")
    # Reuse exactly the same finite graph query as for bordered determinants.
    graph = smt_query(pattern, subpatterns, strict_gain=True)
    graph = graph[graph.index("(declare-const m1 Bool)"):]
    return "\n".join([*declarations, *assertions, graph])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=1)
    parser.add_argument("--subpatterns", action="store_true")
    parser.add_argument("pattern")
    args = parser.parse_args()
    print(gain_query(args.pattern, args.degree, args.subpatterns), end="")
