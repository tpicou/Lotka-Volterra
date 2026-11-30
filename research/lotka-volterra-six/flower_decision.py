"""Emit an exact real-arithmetic query for cycles in the two-loop flower.

python flower_decision.py > flower.smt2
The query uses seven positive real parameters. Its verified UNSAT result excludes
weak invasion cycles for every realization. Run --point to verify the concrete
specialization, or check_invasion.py for an independent bordered-minor audit.
"""
import argparse
from fractions import Fraction
from graphlib import TopologicalSorter


def terms(s, r, k, ell):
    """Return denominator and six numerators; works with numbers or expressions."""
    b = [(s >> i) & 1 for i in range(6)]
    a, c, d, e, h, u = r
    den = 1 + b[5] * (k*b[2]*b[4]*b[0] + ell*b[3]*b[1])
    num = b[5] * (u + k*b[2]*(d + b[4]*(h - b[0]*a)) + ell*b[3]*(e - b[1]*c))
    y1, y2 = a*den + num, c*den + num
    y4, y5 = e*den - b[1]*y2, h*den - b[0]*y1
    y3 = d*den + b[4]*y5
    y6 = u*den + k*b[2]*y3 + ell*b[3]*y4
    return den, (y1, y2, y3, y4, y5, y6)


def point_check():
    # Coordinate scaling x=(5 y1,4 y2,50 y3,12 y4,25 y5,y6) gives
    # the normalized arcs of the integer realization throughout POSITIVE.md.
    scale = (5, 4, 50, 12, 25, 1)
    r = [Fraction(v, w) for v, w in zip((-4, -3, -1, 4, 6, -7), scale)]
    feasible = {}
    for s in range(63):
        den, vals = terms(s, r, 150, 60)
        if all(vals[i] > 0 for i in range(6) if s & (1 << i)):
            feasible[s] = [v / den for v in vals]
    graph = {t: [s for s in feasible if t != s
                 and all(feasible[s][i] >= 0 for i in range(6) if (t & ~s) & (1 << i))
                 and all(feasible[t][i] <= 0 for i in range(6) if (s & ~t) & (1 << i))]
             for t in feasible}
    order = list(TopologicalSorter(graph).static_order())
    if len(order) != 18 or sum(map(len, graph.values())) != 44:
        raise RuntimeError("Mismatch with the exact enumeration in flower.py")
    print("The normalized seven-parameter formula reproduces 18 vertices and 44 edges.")


def smt():
    print("(set-logic QF_NRA)")
    for name in ("k", "ell", "x1", "x2", "x3", "x4", "x5"):
        print(f"(declare-const {name} Real)\n(assert (> {name} 0))")
    growth = ("(- x1 1)", "(- x2 1)", "(- x3 x5)", "(+ x4 x2)", "(+ x5 x1)",
              "(- 1 (+ (* k x3) (* ell x4)))")
    for i, value in enumerate(growth, 1):
        print(f"(define-fun r{i} () Real {value})")
    # The empty support is never on a cycle: any nonempty feasible S has a
    # positive grower by the P property, so there is no S -> empty edge.
    for s in range(1, 63):
        b = [(s >> i) & 1 for i in range(6)]
        def put(name, expression):
            print(f"(define-fun {name}_{s} () Real {expression})")
            return f"{name}_{s}"
        den = put("d", f"(+ 1 (* {b[5]*b[2]*b[4]*b[0]} k) (* {b[5]*b[3]*b[1]} ell))")
        num = put("t", f"(* {b[5]} (+ r6 (* k {b[2]} (+ r3 (* {b[4]} (- r5 (* {b[0]} r1))))) "
                       f"(* ell {b[3]} (- r4 (* {b[1]} r2)))))")
        v1 = put("v1", f"(+ (* r1 {den}) {num})")
        v2 = put("v2", f"(+ (* r2 {den}) {num})")
        v4 = put("v4", f"(- (* r4 {den}) (* {b[1]} {v2}))")
        v5 = put("v5", f"(- (* r5 {den}) (* {b[0]} {v1}))")
        v3 = put("v3", f"(+ (* r3 {den}) (* {b[4]} {v5}))")
        put("v6", f"(+ (* r6 {den}) (* k {b[2]} {v3}) (* ell {b[3]} {v4}))")
        print(f"(declare-const marked_{s} Bool)")
        feasible = " ".join(f"(> v{i+1}_{s} 0)" for i in range(6) if b[i])
        print(f"(assert (=> marked_{s} (and {feasible})))")
    print("(assert (or " + " ".join(f"marked_{s}" for s in range(1, 63)) + "))")
    for s in range(1, 63):
        edges = []
        for t in range(1, 63):
            # A feasible proper sub-support cannot be saturated on S when S
            # itself is feasible, by the unique saturated equilibrium on S.
            if not t & ~s:
                continue
            tests = [f"marked_{t}"]
            for i in range(6):
                if ((t & ~s) >> i) & 1:
                    tests.append(f"(>= v{i+1}_{s} 0)")
                if ((s & ~t) >> i) & 1:
                    tests.append(f"(<= v{i+1}_{t} 0)")
            edges.append("(and " + " ".join(tests) + ")")
        print(f"(assert (=> marked_{s} (or " + " ".join(edges) + ")))")
    print("(check-sat)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--point", action="store_true")
    if parser.parse_args().point:
        point_check()
    else:
        smt()
