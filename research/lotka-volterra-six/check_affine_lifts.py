"""Check the necessary interaction signs for homogeneous and affine invariant hyperplanes."""
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path

import four_core
from classify import (FAST_OBSTRUCTIONS, MOTIFS, classify, components, cycles,
                      matching_certificate, parse, reduced_terminal)
from clone_quotient import compatible_patterns, quotient_domains


HERE = Path(__file__).resolve().parent


def possible_hyperplanes(rows, *, nonzero_intercept=False):
    vertices = range(len(rows))
    minimum = 1 if nonzero_intercept else 4
    for size in range(minimum, len(rows) + 1):
        for support in combinations(vertices, size):
            outside = set(vertices).difference(support)
            if nonzero_intercept:
                # b*l_j = 0 outside the support and A_ij = l_j inside its rows.
                if any(rows[i][j] != "0" for j in outside for i in support):
                    continue
            elif any(len({rows[i][j] for i in support}) != 1 for j in outside):
                continue
            # Reversing every coefficient sign gives the same hyperplane.
            for tail in product((-1, 1), repeat=size - 1):
                if not nonzero_intercept and all(sign == 1 for sign in tail):
                    continue
                signs = dict(zip(support, (1, *tail)))
                if all(signs[i] != signs[j] or "-" in (rows[i][j], rows[j][i])
                       for i, j in combinations(support, 2)):
                    yield support, signs


def check_affine_controls():
    # sum(x) = 1 for logistic total abundance. Every coefficient has the same sign.
    logistic = ((-1,) * 6,) * 6
    # 1 + x_0 - x_1 = 0 on a proper closed support, with an outgoing arrow to species 2.
    closed = ((-1,0,0), (0,-1,0), (2,0,-1))
    for matrix, rates, alpha, b, ell in (
        (logistic, (1,)*6, (1,)*6, -1, (-1,)*6),
        (closed, (-1,1,1), (1,-1,0), 1, (-1,-1,0)),
    ):
        vertices = range(len(rates))
        if any(alpha[i]*rates[i] != b*ell[i] for i in vertices):
            raise ValueError("The affine control fails the linear coefficient identity")
        for i in vertices:
            for j in range(i,len(rates)):
                if alpha[i]*matrix[i][j] + alpha[j]*matrix[j][i] != alpha[i]*ell[j] + alpha[j]*ell[i]:
                    raise ValueError("The affine control fails the quadratic coefficient identity")
        rows = ["".join("-" if a < 0 else "+" if a > 0 else "0" for a in row) for row in matrix]
        support = tuple(i for i in vertices if alpha[i])
        signs = {i:alpha[i] for i in support}
        if (support,signs) not in possible_hyperplanes(rows,nonzero_intercept=True):
            raise ValueError("The sign test excluded a realized affine hyperplane")
    # Reverse the outgoing arrow of the second control. The same support now receives an input.
    if any(support == (0,1) for support,_ in possible_hyperplanes(("-0+","0-0","00-"),nonzero_intercept=True)):
        raise ValueError("An external input into the affine support escaped the test")


def pair_quotients(rows, i, j):
    blocks = [(k, j) if k == i else (k,) for k in range(6) if k != j]
    return compatible_patterns(quotient_domains(rows, blocks), negative_diagonal=False)


@lru_cache(maxsize=None)
def canonical_quotient(pattern):
    rows = pattern.split("/")
    return min("/".join("".join(rows[i][j] for j in order) for i in order)
               for order in permutations(range(5)))


@lru_cache(maxsize=None)
def quotient_classification(pattern):
    rows = pattern.split("/")
    if any(row[i] != "-" for i, row in enumerate(rows)):
        return {"verdict": "nonnegative diagonal"}
    if any(signs.count("-") != 1 for _, signs in cycles(rows, range(5))):
        return {"verdict": "cycle violation"}
    # Adding an independent, self-regulating singleton preserves the five-species verdict.
    padded = "/".join([*(row + "0" for row in rows), "00000-"])
    return classify(padded)


def quotient_verdict(pattern):
    return quotient_classification(pattern)["verdict"]


def check_quotient_controls():
    # A mixed outgoing block can be positive, negative or exactly zero.
    positive = parse("-00000/0-0000/+--000/000-00/0000-0/00000-")
    quotients = tuple(pair_quotients(positive, 0, 1))
    if len(quotients) != 3 or any(quotient_verdict(canonical_quotient(p)) != "qualitatively permanent"
                                  for p in quotients):
        raise ValueError("The mixed-block positive control failed")
    negative = tuple(pair_quotients(parse(FAST_OBSTRUCTIONS["C1"]), 0, 3))
    if {canonical_quotient(p) for p in negative} != {canonical_quotient(MOTIFS[3])}:
        raise ValueError("C1 failed to reproduce precisely the published M4 quotient")
    if quotient_verdict(canonical_quotient(MOTIFS[3])) != "not qualitatively permanent":
        raise ValueError("The classifier missed the negative M4 control")
    # The unrestricted enumeration must expose nonnegative diagonals when both rows allow them.
    reciprocal = parse("-+0000/+-0000/00-000/000-00/0000-0/00000-")
    if {q[0] for q in pair_quotients(reciprocal, 0, 1)} != set("-0+"):
        raise ValueError("The unrestricted diagonal sign control failed")


@lru_cache(maxsize=1)
def strict_graph_records():
    """Actual five-species exact queries certifying an acyclic strict-gain graph."""
    certified = {}
    inventory = {
        "invasion-eight.tsv": {"linear1_strict"},
        "invasion-dense-five.tsv": {"linear1_strict"},
        "invasion-pivots.tsv": {"pivot-sign_strict", "pivot-two_strict",
                                "pivot-schur_strict", "flux_strict"},
    }
    for table, allowed in inventory.items():
        with (HERE / table).open(encoding="ascii", newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                if (row["pattern"].count("/") == 4 and row["mode"] == "exact"
                        and row["encoding"] in allowed):
                    certified[row["pattern"]] = row["encoding"]
    return certified


def effective_signs(rows, prefix, source, target):
    """Schur path terms have positive principal-minor factors."""
    signs = four_core.path_signs(rows, source, target, prefix) - {0}
    if len(signs) == 2:
        return "-0+"
    if not signs:
        return "0"
    return "+" if 1 in signs else "-"


@lru_cache(maxsize=None)
def four_species_order(pattern):
    rows = pattern.split("/")
    return four_core.admissible(rows) and four_core.certify(rows)


def check_matching_leaves(rows, reasons, four_patterns):
    vertices = tuple(range(5))
    if not matching_certificate(rows, vertices):
        raise ValueError("Five-species matching did not replay without the padding species")
    for size in range(6):
        for prefix in combinations(vertices, size):
            remaining = tuple(i for i in vertices if i not in prefix)
            if len(remaining) <= 2:
                continue  # The positive-equilibrium P-matrix pair lemma always applies.
            why = reduced_terminal(rows, set(remaining), set(prefix))
            if why is None:
                continue  # Matching must continue to a larger resident prefix.
            reason = (len(remaining), why)
            reasons[reason] += 1
            if reason == (3, "real P-matrix triple without a negative triangle"):
                for cycle in permutations(remaining):
                    if all("-" in effective_signs(rows, prefix, i, j)
                           for i, j in zip(cycle, cycle[1:] + cycle[:1])):
                        raise ValueError("Triple completion admits a negative triangle")
            elif reason == (4, "admissible reduced sign patterns on at most four species"):
                entries = ["-" if i == j else effective_signs(rows, prefix, j, i)
                           for i in remaining for j in remaining]
                for signs in product(*entries):
                    pattern = "/".join("".join(signs[k:k+4]) for k in range(0, 16, 4))
                    if not four_species_order(pattern):
                        raise ValueError(("Missing strict four-species order", pattern))
                    four_patterns.add(pattern)
            else:
                raise ValueError(("Unsupported matching completion", reason))


def check_fixed_realization_proofs(classes):
    counts = Counter()
    leaves = Counter()
    four_patterns = set()
    for pattern in sorted(classes):
        result = quotient_classification(pattern)
        if result["verdict"] != "qualitatively permanent":
            raise ValueError(("Expected a positive quotient", pattern))
        blocks = {tuple(block["species"]): block for block in result["blocks"]}
        if set(blocks) != {(1, 2, 3, 4, 5), (6,)}:
            raise ValueError("Expected a single five-species block and the uncoupled singleton")
        rows = pattern.split("/")
        core = blocks[(1, 2, 3, 4, 5)]
        reason = core["criterion"]
        if reason == "acyclic invasion graph from real arithmetic":
            template = core["template"]
            if canonical_quotient(template) != pattern or template not in strict_graph_records():
                raise ValueError(("Missing exact strict-gain graph record", template))
            counts[strict_graph_records()[template]] += 1
        elif reason == "growth signs and saturated-support matching":
            check_matching_leaves(rows, leaves, four_patterns)
            counts["matching"] += 1
        elif reason == "qualitative diagonal Lyapunov stability":
            if any(len(path) >= 3 for path, _ in cycles(rows, range(5))):
                raise ValueError("Diagonal Lyapunov test failed on the five-species core")
            counts["diagonal Lyapunov stability"] += 1
        else:
            raise ValueError(("Unsupported fixed-realization proof", reason))
    print("Fixed-realization proof counts:", dict(sorted(counts.items())))
    print("Nontrivial matching completions by type:", dict(sorted(leaves.items())),
          f"with strict sequential certificates on all {len(four_patterns)} effective four-species matrices.")


def check_proportional_planes(records):
    check_quotient_controls()
    hosts = partitions = instances = 0
    labelled = set()
    classes = set()
    for record in records:
        rows = parse(record["pattern"])
        has_pair = False
        for i, j in combinations(range(6), 2):
            quotients = tuple(pair_quotients(rows, i, j))
            if quotients:
                has_pair = True
                partitions += 1
            for quotient in quotients:
                canonical = canonical_quotient(quotient)
                verdict = quotient_verdict(canonical)
                if verdict != "qualitatively permanent":
                    raise ValueError((record["pattern"], (i, j), quotient, verdict))
                instances += 1
                labelled.add(quotient)
                classes.add(canonical)
        hosts += has_pair
    check_fixed_realization_proofs(classes)
    print(f"Among {15 * len(records):,} pair partitions on {len(records)} hosts, "
          f"{hosts} hosts admit {partitions} sign-compatible pairs and {instances} quotient instances. "
          f"All {len(labelled)} distinct quotient matrices ({len(classes)} up to relabelling) "
          f"have negative diagonal, admissible cycles and positive certificates.")


def main():
    check_affine_controls()
    control = parse("-00000/--0000/00-000/00--00/0000-0/00000-")
    if not any(support == (0, 1, 2, 3) and tuple(signs.values()) == (1, 1, -1, -1)
               for support, signs in possible_hyperplanes(control)):
        raise ValueError("The two negative pairs should pass the necessary sign test")
    from historical_frontier import original_keys
    from unresolved import recipient_pattern
    records = [{"pattern": recipient_pattern(g, n)} for g, n in original_keys()]
    check_proportional_planes(records)
    for row in records:
        rows = parse(row["pattern"])
        if len(next(components(rows))) != len(rows):
            raise ValueError("Expected every unresolved interaction graph to be strongly connected")
        noninhibitory = {(i,j) for i,j in combinations(range(6),2) if "-" not in (rows[i][j],rows[j][i])}
        if not any(all(pair in noninhibitory for pair in combinations(triple,2))
                   for triple in combinations(range(6),3)):
            raise ValueError(("Missing three-species sign obstruction", row["pattern"]))
        candidate = next(possible_hyperplanes(rows,nonzero_intercept=True), None)
        if candidate:
            raise ValueError(("Nonzero-intercept candidate", row["pattern"], candidate))
        candidate = next(possible_hyperplanes(rows), None)
        if candidate:
            raise ValueError((row["pattern"], candidate))
    print(f"All {len(records)} residual patterns exclude mixed-sign linear "
          "Darboux supports of size four or more by their interaction signs.")
    print(f"All {len(records)} residual patterns exclude every nonzero-intercept affine hyperplane. "
          f"All {32*len(records):,} full-support coefficient sign assignments fail, "
          "and a three-species obstruction exists in every pattern.")


if __name__ == "__main__":
    main()
