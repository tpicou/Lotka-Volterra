"""Find all maximal six-species hosts containing an unresolved sign pattern.

Run without arguments to verify frontier-cover.tsv. Use --minimal for residuals with
no proper residual subpattern and --strong FILE to check every one of their deletions.
Use --output FILE to regenerate the selected table.
"""
import argparse
import csv
from functools import lru_cache
from itertools import permutations
from pathlib import Path

from anchored_graph import canonical_masks
from classify import components, embedding, parse
from unresolved import recipient_pattern


HERE = Path(__file__).resolve().parent
VERTICES = range(6)


def residual_columns(records):
    """For each labelled arc, index the residuals containing a positive or negative arrow."""
    positive = [[0] * 6 for _ in VERTICES]
    negative = [[0] * 6 for _ in VERTICES]
    off_diagonal = sum(1 << (6 * j + i) for i in VERTICES for j in VERTICES if i != j)
    seen = set()
    for index, record in enumerate(records):
        support = int(record["support_hex"], 16)
        signs = int(record["negative_hex"], 16)
        if (support, signs) in seen or support & ~off_diagonal or signs & ~support:
            raise ValueError("Invalid or repeated residual masks")
        seen.add((support, signs))
        if recipient_pattern(support, signs) != record["pattern"]:
            raise ValueError("Residual masks disagree with their signed matrix")
        for target in VERTICES:
            for source in VERTICES:
                arc = 1 << (6 * source + target)
                if source != target and support & arc:
                    column = negative if signs & arc else positive
                    column[target][source] |= 1 << index
    return positive, negative


def compatible_columns(records):
    positive, negative = residual_columns(records)
    all_cases = (1 << len(records)) - 1
    # A host zero allows only an absent arc. Each host sign also allows deletion.
    return [[{"0": all_cases ^ (positive[i][j] | negative[i][j]),
              "+": all_cases ^ negative[i][j],
              "-": all_cases ^ positive[i][j]} for j in VERTICES] for i in VERTICES]


def covered_cases(host, columns, orders, all_cases):
    covered = 0
    for order in orders:
        compatible = all_cases
        for i in VERTICES:
            for j in VERTICES:
                if i != j:
                    compatible &= columns[order[i]][order[j]][host[i][j]]
            if not compatible:
                break
        covered |= compatible
    return covered


def census(hosts, records):
    all_cases = (1 << len(records)) - 1
    columns = compatible_columns(records)
    orders = list(permutations(VERTICES))
    active = []
    in_any_host = in_several_hosts = 0
    parsed_hosts = [(host, parse(host)) for host in hosts]
    for host, rows in parsed_hosts:
        matched = covered_cases(rows, columns, orders, all_cases)
        if matched:
            in_several_hosts |= in_any_host & matched
            in_any_host |= matched
            active.append((host, matched))
    if in_any_host != all_cases:
        raise ValueError("A residual has no maximal host")
    lines = ["maximal_host\tunresolved_classes\texclusive_unresolved_pattern"]
    required = 0
    for host, matched in active:
        exclusive = matched & ~in_several_hosts
        witness = ""
        if exclusive:
            index = (exclusive & -exclusive).bit_length() - 1
            witness = records[index]["pattern"]
            # Replay the full exclusivity claim with the individual classifier.
            direct = [pattern for pattern, rows in parsed_hosts
                      if embedding(witness, rows) is not None]
            if direct != [host]:
                raise ValueError("The two containment tests disagree on an exclusive witness")
            required += 1
        lines.append(f"{host}\t{matched.bit_count()}\t{witness}")
    return "\n".join(lines) + "\n", len(active), required


def minimal_residuals(records):
    all_cases = (1 << len(records)) - 1
    columns = compatible_columns(records)
    orders = list(permutations(VERTICES))
    minimal = []
    for index, record in enumerate(records):
        matched = covered_cases(parse(record["pattern"]), columns, orders, all_cases)
        if not matched & (1 << index):
            raise ValueError("A signed graph failed to contain its own representative")
        if matched.bit_count() == 1:
            minimal.append(record)
    return minimal


def check_proper_deletions(minimal, strong):
    """Verify the positive verdict in the census for every SCC of every strict deletion."""
    @lru_cache(maxsize=None)
    def component_key(rows):
        return (len(rows), *canonical_masks(rows))

    required = set()
    checked = 0
    for record in minimal:
        support = int(record["support_hex"], 16)
        negative = int(record["negative_hex"], 16)
        retained = support
        while retained:
            retained = (retained - 1) & support
            rows = recipient_pattern(retained, negative & retained).split("/")
            for block in components(rows):
                induced = tuple("".join(rows[i][j] for j in block) for i in block)
                required.add(component_key(induced))
            checked += 1

    with strong.open(encoding="utf-8-sig", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            key = (int(row["n"]), int(row["support_hex"], 16), int(row["negative_hex"], 16))
            if key in required:
                if int(row["certificate_mask"]) != 8:
                    raise ValueError(f"A proper deletion has a component without a positive proof: {key}")
                required.remove(key)
    if required:
        raise ValueError(f"{len(required)} proper-deletion components are absent from the census")
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hosts", type=Path, default=HERE / "maximal-6.txt")
    parser.add_argument("--residual", type=Path, default=HERE / "unresolved-6.tsv")
    parser.add_argument("--output", type=Path, help="write the regenerated table")
    parser.add_argument("--minimal", action="store_true", help="find the deletion-minimal open classes")
    parser.add_argument("--strong", type=Path, help="verify every proper deletion against this census export")
    args = parser.parse_args()
    if args.strong and not args.minimal:
        parser.error("--strong requires --minimal")
    with args.residual.open(encoding="ascii", newline="") as stream:
        records = list(csv.DictReader(stream, delimiter="\t"))
    if args.minimal:
        minimal = minimal_residuals(records)
        fields = ("support_hex", "negative_hex", "arcs", "labelled", "pattern")
        lines = ["\t".join(fields)] + ["\t".join(record[k] for k in fields) for record in minimal]
        table = "\n".join(lines) + "\n"
        filename = "minimal-unresolved-6.tsv"
        print(f"{len(minimal)} of {len(records)} unresolved classes are minimal under signed arc deletion.")
        if args.strong:
            checked = check_proper_deletions(minimal, args.strong)
            print(f"Verified positive certificates for every component of all {checked:,} proper edge subsets.")
    else:
        hosts = args.hosts.read_text(encoding="ascii").splitlines()
        if len(set(hosts)) != len(hosts):
            raise ValueError("Repeated maximal host")
        table, active, required = census(hosts, records)
        filename = "frontier-cover.tsv"
        print(f"{len(records)} unresolved classes occur in {active} of {len(hosts)} maximal hosts. "
              f"{required} of those hosts have an exclusive witness.")
    if args.output:
        args.output.write_bytes(table.encode("ascii"))
    elif table != (HERE / filename).read_text(encoding="ascii"):
        raise ValueError(f"Regenerated residual table disagrees with {filename}")


if __name__ == "__main__":
    main()
