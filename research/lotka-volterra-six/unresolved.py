"""Extract the open six-species classes from a full census --strong export."""
import argparse
import csv
from collections import Counter
from itertools import permutations
from math import factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent


def recipient_pattern(support, negative):
    rows = []
    for target in range(6):
        symbols = []
        for source in range(6):
            bit = 1 << (6 * source + target)
            symbols.append("-" if source == target or negative & bit else
                           "+" if support & bit else "0")
        rows.append("".join(symbols))
    return "/".join(rows)


def orbit_size(pattern):
    rows = pattern.split("/")
    stabilizer = sum(all(rows[i][j] == rows[order[i]][order[j]]
                         for i in range(6) for j in range(6))
                     for order in permutations(range(6)))
    return factorial(6) // stabilizer


def extract(strong, edges):
    records = []
    with strong.open(encoding="utf-8-sig", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            if row["n"] == "6" and int(row["certificate_mask"]) == 0:
                support = int(row["support_hex"], 16)
                negative = int(row["negative_hex"], 16)
                if negative & ~support:
                    raise ValueError("Negative arc outside the support")
                pattern = recipient_pattern(support, negative)
                records.append((support.bit_count(), support, negative, pattern))
    if len(set(records)) != len(records):
        raise ValueError("Duplicate representative")
    class_counts = Counter()
    label_counts = Counter()
    lines = ["support_hex\tnegative_hex\tarcs\tlabelled\tpattern"]
    for arcs, support, negative, pattern in sorted(records):
        size = orbit_size(pattern)
        class_counts[arcs] += 1
        label_counts[arcs] += size
        lines.append(f"{support:x}\t{negative:x}\t{arcs}\t{size}\t{pattern}")
    with edges.open(encoding="utf-8-sig", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            arcs = int(row["arcs"])
            actual = class_counts.pop(arcs, 0), label_counts.pop(arcs, 0)
            expected = int(row["unresolved_classes"]), int(row["unresolved_labelled"])
            if actual != expected:
                raise ValueError(f"At {arcs} arcs, export gives {actual}, census gives {expected}")
    if class_counts or label_counts:
        raise ValueError("Missing arc count in census")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("strong", type=Path, help="full census --strong export")
    parser.add_argument("--edges", type=Path, default=HERE / "census-edges.tsv")
    parser.add_argument("--output", type=Path, help="write regenerated TSV")
    args = parser.parse_args()
    result = extract(args.strong, args.edges)
    if args.output:
        args.output.write_bytes(result.encode("ascii"))
    elif result != (HERE / "unresolved-6.tsv").read_text(encoding="ascii"):
        raise ValueError("unresolved-6.tsv differs from the regenerated export")
    print(f"Verified {len(result.splitlines()) - 1} open classes and their labelled orbit sizes")


if __name__ == "__main__":
    main()
