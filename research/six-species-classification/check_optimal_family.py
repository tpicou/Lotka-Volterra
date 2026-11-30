"""Enumerate the signed interactions in the family extending the eleven-arc optimal-mixture case."""
import argparse
from collections import Counter
from itertools import product

from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
from classify import classify, cycles


BASE = 0x762908420, 0x700100420
COEFFICIENTS = ((1,0), (5,1), (4,0))
POSITIVE_KEYS = {
    ("0","0","0"): BASE,
    ("+","0","0"): (0x7618a2210,0x641020200),
    ("0","+","0"): (0x6e2928420,0x682008020),
    ("0","0","-"): (0x7a18b0210,0x6800b0010),
    ("0","+","-"): (0x6e4870c08,0x640050c00),
    ("+","0","-"): (0x76a8a1204,0x368001200),
}


def violating_cycles(signs):
    if signs[0] == "-":
        yield (0,1,4,5), "--++"
    if signs[1] == "-":
        yield (1,5,4), "--+"
    if signs[2] == "+":
        yield (0,4,5), "+++"
    if signs[:2] == ("+","+"):
        yield (0,1,5), "+++"


def verify(dimensions, show=False):
    original = pattern_from_masks(*BASE).split("/")
    if any(original[i][j] != "0" for i,j in COEFFICIENTS):
        raise ValueError("Expected all three optional coefficients to vanish at the base")
    counts = Counter()
    for free in product("0+-", repeat=dimensions):
        signs = free + ("0",)*(3-dimensions)
        rows = original.copy()
        for (i,j),sign in zip(COEFFICIENTS, signs):
            rows[i] = rows[i][:j] + sign + rows[i][j+1:]
        passes = signs[0] != "-" and signs[1] != "-" and signs[:2] != ("+","+") and signs[2] != "+"
        key = canonical_masks(rows)
        signed_cycle = next(((vertices, edges) for vertices,edges in cycles(rows,range(6))
                             if edges.count("-") != 1), None)
        if passes:
            if key != POSITIVE_KEYS.get(signs) or signed_cycle is not None:
                raise ValueError(f"Unexpected admissible sign class for {signs}")
            verdict = classify("/".join(rows))
            if verdict["verdict"] != "qualitatively permanent":
                raise ValueError(f"Missing permanence proof for {signs}: {verdict}")
            evidence = f"permanent {key[0]:x}:{key[1]:x}"
            counts["permanent"] += 1
        else:
            if signed_cycle is None or signs in POSITIVE_KEYS:
                raise ValueError(f"Missing violating directed cycle for {signs}")
            witnesses = list(violating_cycles(signs))
            if not witnesses:
                raise ValueError(f"No listed cycle applies to {signs}")
            for vertices,expected_signs in witnesses:
                edges = "".join(rows[j][i] for i,j in zip(vertices,vertices[1:]+vertices[:1]))
                if edges != expected_signs or edges.count("-") == 1:
                    raise ValueError(f"Invalid signed witness for {signs}: {vertices} has {edges}")
            vertices,edges = witnesses[0]
            path = "->".join(str(i+1) for i in (*vertices,vertices[0]))
            evidence = f"cycle {path} ({edges})"
            counts["cycle"] += 1
        if show:
            print(" ".join(free), evidence, sep="\t")
    expected = (3,6) if dimensions == 2 else (6,21)
    if (counts["permanent"],counts["cycle"]) != expected:
        raise ValueError(f"Unexpected sign-class totals: {counts}")
    return expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimensions", choices=(2,3), type=int, default=3)
    parser.add_argument("--show", action="store_true", help="Print the canonical class or violating signed cycle")
    args = parser.parse_args()
    positive,negative = verify(args.dimensions,args.show)
    print(f"Verified {positive} permanent sign classes and {negative} explicit cycle violations.")
