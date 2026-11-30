"""Certify the finite rule based on minimal open patterns and their positive exceptions."""
import argparse
import csv
from itertools import permutations
from pathlib import Path

from anchored_graph import canonical_masks
from classify import cycles
from frontier_cover import VERTICES, compatible_columns, covered_cases
from historical_frontier import original_keys
from unresolved import recipient_pattern

HERE = Path(__file__).resolve().parent
HEADER = "support_hex\tnegative_hex\n"


def read_table(name):
    with (HERE / name).open(encoding="ascii", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def key(row):
    return int(row["support_hex"], 16), int(row["negative_hex"], 16)


def additions(pattern):
    """Extend a labelled six-vertex matrix by exactly one signed present arc."""
    rows = pattern.split("/")
    for i, row in enumerate(rows):
        for j, entry in enumerate(row):
            if entry == "0":
                for sign in ("+", "-"):
                    extended = rows.copy()
                    extended[i] = row[:j] + sign + row[j + 1:]
                    yield extended


def boundary(strong):
    minimal = read_table("minimal-unresolved-6.tsv")
    residual = {key(row) for row in read_table("unresolved-6.tsv")}
    columns = compatible_columns(minimal)
    orders = list(permutations(VERTICES))
    mask = (1 << len(minimal)) - 1
    family = {k for k in original_keys()
              if covered_cases(recipient_pattern(*k).split("/"), columns, orders, mask)}
    if not residual <= family or not {key(r) for r in minimal} <= residual:
        raise ValueError("The signed minimal patterns fail to cover the residuals")

    # A path from a minimal pattern to an admissible obstruction-free host
    # stays admissible, obstruction-free and strongly connected at every step.
    adjacent = set()
    for k in family:
        for rows in additions(recipient_pattern(*k)):
            if all(signs.count("-") == 1 for _, signs in cycles(rows, VERTICES)):
                adjacent.add(canonical_masks(rows))

    required = family | adjacent
    flags = {}
    with strong.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            if row["n"] == "6":
                k = key(row)
                if k in required:
                    if k in flags:
                        raise ValueError(f"Repeated strong class {k}")
                    flags[k] = int(row["certificate_mask"])
    if set(flags) != required:
        raise ValueError("An admissible signed extension is missing from the strong census")
    for k in family:
        if flags[k] != (0 if k in residual else 8):
            raise ValueError(f"Incorrect open or permanent verdict in the proposed family: {k}")
    for k in adjacent - family:
        if flags[k] in (0, 8):
            raise ValueError(f"An obstruction-free one-arc extension escapes the family: {k}")
    exceptions = sorted(family - residual)
    return exceptions, len(minimal), len(residual), len(adjacent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strong", type=Path, required=True)
    parser.add_argument("--output", type=Path, help="write the regenerated exception table")
    args = parser.parse_args()
    exceptions, minima, residuals, extensions = boundary(args.strong)
    data = HEADER + "".join(f"{g:x}\t{n:x}\n" for g, n in exceptions)
    if args.output:
        args.output.write_bytes(data.encode("ascii"))
    elif (HERE / "positive-superpattern-exceptions.tsv").read_text(encoding="ascii") != data:
        raise ValueError("The archived positive exception list differs")
    print(f"Verified {minima} minimal patterns, {residuals} open classes, "
          f"{len(exceptions)} positive exceptions and {extensions} distinct admissible one-arc extensions.")


if __name__ == "__main__":
    main()
