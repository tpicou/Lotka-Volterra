"""Check the reciprocal-pair rule on the full strongly connected six-species census."""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from classify import NEW_OBSTRUCTIONS, FAST_OBSTRUCTIONS, TERMINAL_OBSTRUCTIONS, classify, cycles
from reciprocal_rule import reciprocal_features, support_mask
from witness_faces import hurwitz_minors


def check_spanning_paths():
    """Place the sole inhibitory arc at each position on the full directed loop."""
    for inhibitory in range(6):
        rows = [["-" if i == j else "0" for j in range(6)] for i in range(6)]
        for source in range(6):
            target = (source + 1) % 6
            rows[target][source] = "-" if source == inhibitory else "+"
            if source < 5:
                rows[source][target] = "+" if source == inhibitory else "-"
        pattern = "/".join("".join(row) for row in rows)
        if classify(pattern)["verdict"] != "qualitatively permanent":
            raise ValueError(f"Missing spanning path proof for {pattern}")

        # The signed loop has forward magnitude 4 and reverse tree magnitude 1/4.
        # With growth r = -A 1 its Jacobian at the all-ones equilibrium is A.
        matrix = [[Fraction(-1 if i == j else 0) for j in range(6)] for i in range(6)]
        for source in range(6):
            target = (source + 1) % 6
            sign = -1 if rows[target][source] == "-" else 1
            matrix[target][source] = 4 * sign
            if source < 5:
                matrix[source][target] = Fraction(-sign, 4)
        if hurwitz_minors(matrix)[4] != -3757521208:
            raise ValueError(f"Unstable-equilibrium control failed for {pattern}")


def check_open_realizations():
    """Exhibit a realization outside the diagonal-stability hypothesis for each open graph."""
    frontier = Path(__file__).with_name("unresolved-6.tsv")
    with frontier.open(encoding="ascii", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            rows = row["pattern"].split("/")
            path = next((p for p, _ in cycles(rows, range(6)) if len(p) >= 3), None)
            if path is None:
                raise ValueError(f"No long cycle in {row['pattern']}")
            signed = {"-": -1, "+": 1, "0": 0}
            matrix = [[-100 if i == j else signed[x] for j, x in enumerate(entries)]
                      for i, entries in enumerate(rows)]
            for source, target in zip(path, path[1:] + path[:1]):
                matrix[target][source] *= 400
            if all(minor >= 0 for minor in hurwitz_minors(matrix)):
                raise ValueError(f"Unverified instability in {row['pattern']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strong", required=True, type=Path)
    args = parser.parse_args()
    check_spanning_paths()
    check_open_realizations()
    counts = [Counter(), Counter()]
    features = lru_cache(None)(reciprocal_features)
    extras = {**NEW_OBSTRUCTIONS, **FAST_OBSTRUCTIONS, **TERMINAL_OBSTRUCTIONS}
    inside = [set(), set()]
    for name, pattern in extras.items():
        _, disjoint, path_and_edge = features(support_mask(pattern.split("/")))
        for group, contains in zip(inside, (disjoint, path_and_edge)):
            if not contains:
                group.add(name)
    if inside != [set(), {"T1","T2","F1","F2","B1"}]:
        raise ValueError(f"Unexpected additional seeds in the two families: {inside}")
    eleven = 0
    with args.strong.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["n"] != "6":
                continue
            support = int(row["support_hex"],16)
            mask = int(row["certificate_mask"])
            pairs, disjoint, path_and_edge = features(support)
            for group, contains in zip(counts, (disjoint,path_and_edge)):
                if not contains:
                    group["open" if mask == 0 else "positive" if mask == 8 else "negative"] += 1
            if mask == 0 and support.bit_count() == 11:
                if pairs != 5:
                    raise ValueError("An unresolved eleven-interaction class lacks a reciprocal tree")
                eleven += 1
    expected = [Counter(positive=372166, negative=21945),
                Counter(positive=605644, negative=64121)]
    if counts != expected:
        raise ValueError(f"Reciprocal family census disagrees with the theorem: {counts}")
    print("Without disjoint reciprocal pairs:", dict(counts[0]))
    print("Without a reciprocal path on three species disjoint from a reciprocal pair:", dict(counts[1]))
    print(f"All {eleven} open eleven-interaction cases have five reciprocal pairs.")


if __name__ == "__main__":
    main()
