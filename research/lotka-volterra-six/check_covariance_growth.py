"""Rebuild and verify the support scopes for the covariance certificates."""
import argparse
import csv
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
from covariance_growth import CovarianceGrowth
from mixture_elimination import check_mixtures

HERE = Path(__file__).resolve().parent


class CovarianceReplay:
    """The existing exact mixture checker calls this rule on propagated sign strata."""

    def __init__(self, pattern):
        self.solver = CovarianceGrowth(pattern)
        # The shared replay verifies every entry in the optional cofactor-hint table.
        # Covariance derives all its comparisons directly from the sign pattern.
        self.used, self.hints = set(), {}

    def check(self, index, vertices, record):
        _, high, low = record
        return self.solver.excludes(vertices, high, low)


def verify(job):
    graph, negative, field = job
    pattern = pattern_from_masks(graph, negative)
    if canonical_masks(pattern.split("/")) != (graph, negative):
        raise ValueError("Noncanonical covariance pattern")
    if not field or field == "LIMIT":
        raise ValueError("Incomplete itinerary enumeration")
    check_mixtures(pattern, field, CovarianceReplay(pattern))
    return graph, negative


def check_controls():
    # At two monodominant equilibria with independent self-limitation, either
    # species has positive mean invasion for any mixture charging both.
    diagonal = "/".join("".join("-" if i == j else "0" for j in range(6)) for i in range(6))
    if not CovarianceGrowth(diagonal).excludes((1,2)):
        raise ValueError("Missed the independent-species positive control")
    # The rational N1 attracting cycle has a separately replayed strictly
    # nonpositive growth mixture. Give the rule the exact realized signs too.
    from fractions import Fraction
    from witness_faces import equilibrium
    example = next(r for r in json.loads((HERE/"witnesses-pruned.json").read_text()) if r["sample"] == "N1")
    matrix = [list(map(Fraction, row)) for row in example["A"]]
    r = list(map(Fraction, example["r"]))
    pattern = "/".join("".join("+" if a > 0 else "-" if a < 0 else "0" for a in row) for row in matrix)
    high, low = [0]*6, [0]*6
    for s in range(63):
        _, rates = equilibrium(matrix, r, [i for i in range(6) if s >> i & 1])
        for i, rate in enumerate(rates):
            if not s >> i & 1:
                (high if rate > 0 else low)[i] |= 1 << s
    if CovarianceGrowth(pattern).excludes(tuple(example["cycle"]), high, low):
        raise ValueError("Excluded the realized N1 nonpositive mixture")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", required=True, nargs="+")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    check_controls()
    with (HERE/"covariance-growth.tsv").open(encoding="ascii") as fd:
        wanted = [(int(r["support_hex"],16), int(r["negative_hex"],16))
                  for r in csv.DictReader(fd, delimiter="\t")]
    if not wanted or wanted != sorted(set(wanted)):
        raise ValueError("Expected unique canonical cases in numeric order")
    with tempfile.TemporaryDirectory() as tmp:
        inp = Path(tmp)/"cases.tsv"
        inp.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in wanted), encoding="ascii")
        completed = subprocess.run([*args.scope_command, "portfolio-closure", str(inp),
                                    str(args.workers), "120000"], capture_output=True, text=True, check=True)
    rows = [(int(r["support_hex"],16), int(r["negative_hex"],16), r["cycle_support_masks"])
            for r in csv.DictReader(completed.stdout.splitlines(), delimiter="\t")]
    if sorted((a,b) for a,b,_ in rows) != wanted:
        raise ValueError("Path enumeration returned different case keys")
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        confirmed = list(pool.map(verify, rows))
    print(f"Reproduced {len(confirmed)} covariance permanence certificates and both controls.")


if __name__ == "__main__":
    main()
