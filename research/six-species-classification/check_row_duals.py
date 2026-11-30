"""Re-enumerate candidate cycles and replay both solvers on the quantitative row comparisons."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
from itertools import combinations
import gzip
from pathlib import Path
import subprocess
import tempfile

from check_invasion import cvc5_answer, z3_answer
from check_scoped_portfolios import literal_groups, pattern_from_masks
from invasion_query import setup
from portfolio_minors import portfolio_minors
from portfolio_repulsion import portfolio_repels
from row_dual import dual_query, joint_dual_query, minor_expansion, parse_scope_field
from witness_faces import determinant, equilibrium


HERE = Path(__file__).resolve().parent


def checked(query, z3, seconds):
    return z3_answer(z3, query, seconds) == "unsat" and cvc5_answer(query, seconds) == "unsat"


def exact_control(pattern):
    entries, n_gains = setup(pattern)
    gains = [Fraction(2*k+3,k+2) for k in range(n_gains)]
    monomials = [Fraction(1)]
    for gain in gains:
        monomials += [v*gain for v in monomials]
    matrix = [[c*monomials[m] for c,m in row] for row in entries]
    field = [[-x for x in row] for row in matrix]
    n = len(matrix)
    interior = [Fraction(i+2, 2*i+1) for i in range(n)]
    r = [sum(a*z for a,z in zip(row,interior)) for row in matrix]
    expansion = minor_expansion(entries)
    anchor = list(range(0,n,2))
    point, rates = equilibrium(field,r,anchor)
    def minor(rows, cols):
        actual = sum(c*monomials[m] for m,c in expansion(rows,cols).items())
        want = determinant([[matrix[i][j] for j in cols] for i in rows]) if rows else 1
        if actual != want:
            raise RuntimeError("Mixed determinant coefficient mismatch")
        return actual
    for i in range(n):
        other = [j for j in range(n) if j != i]
        for size in range(3):
            for residents in combinations(other,size):
                for columns in combinations(other,size):
                    den = minor(residents,columns)
                    if not den:
                        continue
                    nums = [minor(residents[:t]+(i,)+residents[t+1:],columns) for t in range(size)]
                    residual = [minor(residents+(i,),columns+(k,)) for k in range(n)]
                    direct = den*r[i] - sum(d*r[j] for d,j in zip(nums,residents))
                    anchored = sum(residual[k]*point[k] for k in anchor) + den*rates[i]
                    anchored -= sum(d*rates[j] for d,j in zip(nums,residents))
                    if direct != sum(a*z for a,z in zip(residual,interior)) or direct != anchored:
                        raise RuntimeError("Inconsistent row-comparison offset")


def verify_one(job):
    g,h,field,proof,z3,seconds = job
    pattern = pattern_from_masks(int(g,16),int(h,16))
    raw = field.split(",") if field else []
    records = parse_scope_field(field)
    if proof == "full":
        if not checked(dual_query(pattern,records), z3, seconds):
            raise RuntimeError(f"Unexcluded cycle in {g}:{h}")
    elif proof.startswith("joint/"):
        indices = [int(x) for x in proof.removeprefix("joint/").split(",")]
        if not indices or indices != sorted(set(indices)) or indices[0] < 0 or indices[-1] >= len(records):
            raise ValueError("Invalid joint comparison indices")
        for index in indices:
            record = records[index]
            anchors = [63] + [s for s in range(1,63) if record[0] >> s & 1]
            if not checked(joint_dual_query(pattern,record,anchors,groups=True),z3,seconds):
                raise RuntimeError(f"Invalid joint row comparison at branch {index} in {g}:{h}")
        remaining = [item for k,item in enumerate(raw) if k not in indices]
        for group in literal_groups(pattern,remaining,comparisons=True,elimination=True,
                                    minors=True,anchored=True):
            supports = [s for s in range(63) if group >> s & 1]
            if not (portfolio_minors(pattern,supports) or portfolio_repels(pattern,supports)):
                raise RuntimeError(f"Invalid joint-portfolio certificate for {g}:{h}")
    elif proof.startswith("portfolio/"):
        selected = {}
        for item in proof.removeprefix("portfolio/").split(","):
            index, anchor = map(int, item.split("="))
            if not 0 <= index < len(records) or index in selected:
                raise ValueError("Invalid removed cycle index")
            selected[index] = anchor
        for index, anchor in selected.items():
            if not checked(dual_query(pattern,[records[index]],anchor), z3, seconds):
                raise RuntimeError(f"Invalid removed cycle in {g}:{h}")
        remaining = [item for k,item in enumerate(raw) if k not in selected]
        for group in literal_groups(pattern,remaining,comparisons=True):
            supports = [s for s in range(63) if group >> s & 1]
            if not (portfolio_minors(pattern,supports) or portfolio_repels(pattern,supports)):
                raise RuntimeError(f"Invalid mixed-portfolio certificate for {g}:{h}")
    else:
        anchors = [int(s) for s in proof.split(",")]
        if len(anchors) != len(records):
            raise ValueError("Wrong number of feasible anchors")
        for record,anchor in zip(records,anchors):
            if not checked(dual_query(pattern,[record],anchor), z3, seconds):
                raise RuntimeError(f"Unexcluded cycle in {g}:{h}")
    return g,h


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scanner", required=True, help="compiled AnchorScopes executable")
    parser.add_argument("--z3", default="z3", help="Z3 executable")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--seconds", type=int, default=120)
    args = parser.parse_args()
    with gzip.open(HERE / "row-dual.tsv.gz", "rt", encoding="ascii") as f:
        entries = list(csv.DictReader(f, delimiter="\t"))
    expected = {(row["support_hex"],row["negative_hex"]) for row in entries}
    if not entries or len(expected) != len(entries):
        raise RuntimeError("Empty or repeated row-comparison certificate")
    control = entries[0]
    exact_control(pattern_from_masks(int(control["support_hex"],16),int(control["negative_hex"],16)))
    with (HERE / "row-dual-proofs.tsv").open() as f:
        proof_rows = list(csv.DictReader(f, delimiter="\t"))
    hints = {(r["support_hex"],r["negative_hex"]):r for r in proof_rows}
    if set(hints) != expected or len(hints) != len(proof_rows):
        raise ValueError("Proof manifest and classifier index disagree")
    jobs = []
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.tsv"
        for mode in ("closure", "literals"):
            keys = {key for key in hints if hints[key]["scope_mode"] == mode}
            if not keys:
                continue
            path.write_text("support_hex\tnegative_hex\n" +
                            "".join(f"{g}\t{h}\n" for g,h in sorted(keys)), encoding="ascii")
            scanner = str(Path(args.scanner).resolve())
            scan = subprocess.run([scanner, "portfolio-"+mode, str(path), str(args.workers), "120000"],
                                  capture_output=True, text=True, check=True)
            seen = set()
            for line in scan.stdout.splitlines()[1:]:
                g,h,field = line.split("\t")
                if (g,h) in seen or (g,h) not in keys:
                    raise ValueError("Unexpected or repeated scan result")
                seen.add((g,h))
                jobs.append((g,h,field,hints[g,h]["proof"],args.z3,args.seconds))
            if seen != keys:
                raise RuntimeError("Scanner failed to return every component")
    if len(jobs) != len(expected):
        raise RuntimeError("Unknown scope mode")
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        count = sum(1 for _ in pool.map(verify_one,jobs))
    print(f"Verified {count} row-comparison certificates with Z3 and cvc5.")


if __name__ == "__main__":
    main()
