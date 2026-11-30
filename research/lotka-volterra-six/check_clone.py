"""Replay the published M4 cycle and the nine-interaction synchronized realization."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json

from classify import MOTIFS, RELAYS, cycles, embedding
from clone_quotient import clone_obstruction, compatible_patterns, quotient_domains, realize
from witness_faces import check_faces, equilibrium, require


# Beldiman and Halanay, Zenodo v1.4.0, hks_certificates_data.jl and
# hks_certificates_expected_output.txt, record 23744054, M4.
M4 = [
    ["-34553/2500", 0, "150149/2500", 0, 0],
    [0, "-4013/2000000000", "27627/5000", "3567/125", 0],
    ["-26957/25000", 0, "-322547/10000000", "58197/6250", "178977/5000000"],
    [0, "-986511/10000", 0, "-293/625", 0],
    [0, 0, "-574287/1000000", 0, "-244137/5000000"],
]
R = ["-131381/100000", "-42343/200", "-180711/1000", "24787/100", "68337/200"]
CYCLE = [10, 26, 22, 21, 13]
Q_WEIGHT = list(map(Q, ["151/100000", "37/12500", 1, "47/50000000", "109/20000000"]))
VL_WEIGHTS = {
    26: [1, "14463/50000", "13189/1000000"],
    22: ["21/5000000000", 1, "31/500"],
    23: ["9/500", "41/10000000000", 1, "63/1000"],
    29: ["11/1000000", "63/100000", 1, "39/1000000"],
    10: [1, "14463/50000"],
}
HOST = "-000-0/0-000-/00-00+/000--0/000+-+/++-00-"


def exact_example():
    base = [list(map(Q, row)) for row in M4]
    r = list(map(Q, R))
    ranks = clone_obstruction(HOST.split("/"), MOTIFS)
    require(ranks and ranks["motif"] == "M4", "The host does not admit the M4 quotient")
    # Block order now follows published M4 vertex order.
    blocks = [tuple(v-1 for v in ranks["blocks"][j-1]) for j in ranks["embedding"]]
    rows = HOST.split("/")
    require(set(compatible_patterns(quotient_domains(rows, blocks))) == {MOTIFS[3]},
            "Unexpected possible quotient signs")
    assignment = {i:k for k, block in enumerate(blocks) for i in block}
    full = realize(rows, blocks, base)
    full_r = [r[assignment[i]] for i in range(6)]
    def sign(v):
        return "+" if v > 0 else "-" if v < 0 else "0"
    require(["".join(map(sign, row)) for row in full] == rows, "Host sign mismatch")
    require(all(sum(full[i][j] for j in block) == base[assignment[i]][k]
                for i in range(6) for k, block in enumerate(blocks)), "Block-sum failure")
    interior, _ = equilibrium(base, r, range(5))
    lifted = [interior[assignment[i]] for i in range(6)]
    exact_full, _ = equilibrium(full, full_r, range(6))
    require(lifted == exact_full and min(lifted) > 0, "No strictly positive lifted equilibrium")
    faces = check_faces(base, r, CYCLE, VL_WEIGHTS)
    invaders = [step["invader"]-1 for step in faces]
    require(invaders == [4,2,0,3,1], "Wrong sequence of unique expanders")
    # The exact affine vector field for w=log(x_4/x_1) is d*(x_1-x_4).
    d = Q(293, 625)
    require(full_r[3] == full_r[0] and
            [a-b for a, b in zip(full[3], full[0])] == [d,0,0,-d,0,0],
            "The clone log-ratio field is incorrect")
    driver_values = {}
    for k, mask in enumerate(CYCLE):
        support = [i for i in range(5) if mask >> i & 1]
        point, rates = equilibrium(base, r, support)
        require([i for i, gain in enumerate(rates) if gain > 0] == [invaders[k]] and
                all(rates[i] < 0 for i in range(5) if i not in support and i != invaders[k]),
                "Wrong external rates")
        require(invaders[(k+1) % len(CYCLE)] not in support, "Next expanding species already present")
        if 3 not in support:
            driver_values[mask] = point[1]
        require(sum(rates[i]*p for i, p in zip(invaders, Q_WEIGHT)) < 0, "Attraction margin")
        lifted_support = [j for i in support for j in blocks[i]]
        full_point, full_rates = equilibrium(full, full_r, lifted_support)
        require(all(full_point[i] == point[assignment[i]] and full_rates[i] == rates[assignment[i]]
                    for i in range(6)), "Lifted face equilibrium or invasion mismatch")
    require(driver_values == {22: Q(471332804295112510000000,1480244946209359), 21: Q(0)},
            "The two absent-clone driver values do not match the extension proof")
    return {"A": [[str(v) for v in row] for row in full], "r": list(map(str, full_r)),
            "interior": list(map(str, lifted)), "projection": [assignment[i]+1 for i in range(6)]}


def check_minimal_splits():
    """Enumerate every allocation of outgoing motif arcs to the two duplicates."""
    uncovered = []
    for m, motif in enumerate(MOTIFS, start=1):
        old = motif.split("/")
        for v in range(5):
            destinations = [i for i in range(5) if i != v and old[i][v] != "0"]
            for donors in product((v, 5), repeat=len(destinations)):
                rows = [list(row + "0") for row in old] + [list(old[v] + "-")]
                rows[5][v] = "0"
                for i, donor in zip(destinations, donors):
                    rows[i][v] = "0"
                    rows[i][donor] = old[i][v]
                if any(signs.count("-") != 1 for _, signs in cycles(rows, range(6))):
                    continue
                # Check only the pre-existing motifs and relays. A split
                # cannot cover itself through a later obstruction table.
                if any(embedding(h, rows) is not None for h in (*MOTIFS, *RELAYS.values())):
                    continue
                uncovered.append((m, v+1))
                require(embedding(HOST, rows) is not None and
                        embedding("/".join(map("".join, rows)), HOST.split("/")) is not None,
                        "A new minimal split is not the nine-interaction synchrony host")
    require(uncovered == [(4,4), (4,4)], "Unexpected uncovered donor allocations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="print the rational six-species realization")
    args = parser.parse_args()
    example = exact_example()
    check_minimal_splits()
    mixed = ["-+-", "+--", "+--"]
    for number in (Q(-4,3), Q(0), Q(5,3)):
        matrix = realize(mixed, [(0,1,2)], [[number]])
        require(all(all(isinstance(v, Q) for v in row) and sum(row) == number for row in matrix),
                "Mixed-sign block failed to realize exact sum")
    if args.show:
        print(json.dumps(example, indent=2))
    print("Verified the M4 cycle, synchronized realization, matching and expander data, and every minimal motif split.")


if __name__ == "__main__":
    main()
