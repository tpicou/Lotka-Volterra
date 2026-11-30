"""Check two-solver root exclusions and virtual-mixture repulsion of the remaining components."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_condensed_growth import repels_pattern
from check_invasion import cvc5_answer, z3_answer
from check_scoped_portfolios import pattern_from_masks
from ordered_mixtures import ordered_query
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field


HERE = Path(__file__).resolve().parent


def replay(job):
    key, field, omitted, z3, seconds = job
    pattern = pattern_from_masks(*key)
    if canonical_masks(pattern.split("/")) != key or not field or field == "LIMIT":
        raise ValueError("Expected a canonical pattern with complete nonempty closure enumeration")
    raw = field.split(",")
    records = parse_scope_field(field)
    if len(raw) != len(records) or not omitted or tuple(sorted(set(omitted))) != omitted:
        raise ValueError("Malformed closure or root exclusion list")
    if omitted[0] < 0 or omitted[-1] >= len(records):
        raise ValueError("Root exclusion outside the enumerated list")
    signs = PrincipalSigns(pattern)
    for index in omitted:
        scope, high, low = records[index]
        supports = tuple(s for s in range(1, 63) if scope >> s & 1)
        propagated = signs.propagate(high, low)
        if not supports or sum(1 << s for s in supports) != scope or propagated is None:
            raise ValueError(f"Invalid or redundant root exclusion {key}/{index}")
        query = ordered_query(pattern, supports, (scope, *propagated),
                              extra=True, projections=False, feasibility_only=True)
        answers = z3_answer(z3, query, seconds), cvc5_answer(query, seconds)
        if answers != ("unsat", "unsat"):
            raise ValueError(f"Root {index} of {key} has solver answers {answers}")
    kept = ",".join(value for i,value in enumerate(raw) if i not in omitted)
    if kept and not repels_pattern(pattern, kept):
        raise ValueError(f"An active stratum remains open for {key}")
    return len(omitted)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", required=True, nargs="+")
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--z3", required=True)
    parser.add_argument("--seconds", type=int, default=30)
    args = parser.parse_args()
    with (HERE / "filtered-condensed-proofs.tsv").open(encoding="ascii") as stream:
        proof_rows = list(csv.DictReader(stream, delimiter="\t"))
    keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in proof_rows]
    omitted = [tuple(map(int, r["infeasible_roots"].split(","))) for r in proof_rows]
    with (HERE / "filtered-condensed.tsv").open(encoding="ascii") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if reader.fieldnames != ["support_hex", "negative_hex"] or keys != [
            (int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in reader
        ]:
            raise ValueError("Canonical lookup and proof table disagree")
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected distinct canonical keys in numeric order")
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "keys.tsv"
        source.write_text("".join(f"{g:x}\t{n:x}\n" for g,n in keys), encoding="ascii")
        output = subprocess.check_output(
            [*args.scope_command, "portfolio-closure", str(source), str(args.workers), "120000"],
            text=True)
    rows = list(csv.DictReader(output.splitlines(), delimiter="\t"))
    if keys != [(int(r["support_hex"], 16), int(r["negative_hex"], 16)) for r in rows]:
        raise ValueError("Closure scanner returned unexpected keys")
    jobs = [(key, row["cycle_support_masks"], cut, args.z3, args.seconds)
            for key, row, cut in zip(keys, rows, omitted)]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        counts = list(pool.map(replay, jobs))
    print(f"Verified {len(keys)} filtered condensed-growth classes and {sum(counts)} two-solver root exclusions.")


if __name__ == "__main__":
    main()
