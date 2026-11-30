"""Audit the sparse sign-pattern queries against exact equilibria and real solvers.

With no options, compare all proper supports against a separate rational solver.
With --z3 PATH and/or --cvc5 (Python module), also replay the certificate manifest.
An inconclusive answer, parser diagnostic, timeout or disagreement is a failure.
"""
import argparse
import csv
import json
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from math import prod
from pathlib import Path
from random import Random
from runpy import run_path
import subprocess

from classify import CERTIFICATE_TABLES, MOTIFS, NEW_OBSTRUCTIONS, SIX
from flower_decision import smt as flower_query, terms
from gain_lift import gain_query
from invasion_pivots import ENCODINGS as PIVOT_ENCODINGS, query as basis_query
from invasion_query import polynomials, setup, smt_query
from itinerary_query import itinerary_query
from itinerary_pivots import pivot_query


HERE = Path(__file__).resolve().parent
FLOWER = "-0000+/0-000+/00-0+0/0-0-00/-000-0/00++0-"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def exact_controls():
    prior = run_path(str(HERE.parent / "counterexample" / "verify.py"))
    rand = Random(22437)
    for pattern in [FLOWER, SIX, *MOTIFS]:
        n = len(pattern.split("/"))
        for optional in (False, True):
            entries, ng = setup(pattern, optional)
            polys = polynomials(entries)
            intrinsic = polynomials(entries, True)
            for turn in range(4):
                gain = [Fraction(rand.randrange(1, 15), rand.randrange(1, 9))
                        for _ in range(ng)]
                if optional and turn:
                    gain[turn % ng] = 0
                masks = {m for ps in (polys, intrinsic) for poly in ps.values() for m, _ in poly}
                factors = {mask: prod(gain[j] for j in range(ng) if mask >> j & 1)
                           for mask in masks}
                mat = [[-a * (gain[mask.bit_length()-1] if mask else 1) for a, mask in row]
                       for row in entries]
                x = [Fraction(rand.randrange(1, 15), rand.randrange(1, 8))
                     for _ in range(n-1)] + [Fraction(1)]
                r = [-sum(a*b for a, b in zip(row, x)) for row in mat]
                anchor = rand.randrange(1 << n)
                basis, anchored_rates = prior["equilibrium"](mat, r, [j for j in range(n) if anchor >> j & 1])
                for s in range((1 << n) - 1):
                    resident = [j for j in range(n) if s >> j & 1]
                    point, rate = prior["equilibrium"](mat, r, resident)
                    den = (-1)**len(resident) * prior["determinant"](prior["block"](mat, resident))
                    for i in range(n):
                        q = s & ~(1 << i)
                        value = sum(c * factors[m] * x[j] for (m, j), c in polys[q, i].items())
                        alternate = sum(c*factors[m]*r[j] for (m,j),c in intrinsic[q,i].items())
                        anchored = (sum(c*factors[m]*basis[j] for (m,j),c in polys[q,i].items() if anchor >> j & 1)
                                    + sum(c*factors[m]*anchored_rates[j] for (m,j),c in intrinsic[q,i].items()
                                          if not anchor >> j & 1))
                        actual = point[i] if i in resident else rate[i]
                        require(value == alternate == anchored == den * actual, (pattern, optional, turn, s, i))

    # Independent flower derivation, now with tree arcs 6->1, 6->2, 1->5,
    # 2->4, 5->3 explicitly fixed to unit magnitude.
    for _ in range(5):
        k, ell = [Fraction(rand.randrange(1, 15), rand.randrange(1, 6)) for _ in range(2)]
        mat = [[-1,0,0,0,0,1],[0,-1,0,0,0,1],[0,0,-1,0,1,0],
               [0,-1,0,-1,0,0],[-1,0,0,0,-1,0],[0,0,k,ell,0,-1]]
        x = [Fraction(rand.randrange(1, 15), rand.randrange(1, 7)) for _ in range(5)] + [1]
        r = [-sum(a*b for a, b in zip(row, x)) for row in mat]
        for s in range(63):
            resident = [i for i in range(6) if s >> i & 1]
            point, rate = prior["equilibrium"](mat, r, resident)
            den, nums = terms(s, r, k, ell)
            for i in range(6):
                require(nums[i] == den * (point[i] if i in resident else rate[i]), (s, i))


def z3_answer(executable, query, seconds):
    query = query.replace("(check-sat)", "(check-sat-using (then simplify solve-eqs smt))")
    run = subprocess.run([executable, "-in", "-smt2", "-T:" + str(seconds)],
                         input=query, text=True, capture_output=True, timeout=seconds + 15)
    require(run.returncode == 0 and not run.stderr.strip(), run.stderr)
    return run.stdout.strip()


def cvc5_answer(query, seconds):
    import cvc5
    solver = cvc5.Solver()
    solver.setOption("tlimit-per", str(seconds * 1000))
    solver.setOption("check-proofs", "true")
    parser = cvc5.InputParser(solver)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, query, "invasion.smt2")
    manager = parser.getSymbolManager()
    result = []
    while True:
        command = parser.nextCommand()
        if command.isNull():
            break
        answer = command.invoke(solver, manager).strip()
        if answer:
            result.append(answer)
    return "\n".join(result)


def fixed_parameter_query(mat, r, pivot=False):
    """Fix the gain and equilibrium variables to a concrete rational realization."""
    prior = run_path(str(HERE.parent / "counterexample" / "verify.py"))
    pattern = "/".join("".join("+" if a > 0 else "-" if a < 0 else "0" for a in row)
                       for row in mat)
    if pivot in ("unit", "ratio-unit"):
        from invasion_hybrid import hybrid_query
        prior=run_path(str(HERE.parent/"counterexample"/"verify.py"))
        n=len(mat)
        point,_=prior["equilibrium"](mat,r,range(n))
        entries,ng=setup(pattern,True)
        gains=[None]*ng
        for i,row in enumerate(entries):
            for j,(_,mask) in enumerate(row):
                if mask: gains[mask.bit_length()-1]=Fraction(abs(mat[i][j]),-mat[i][i])*point[j]/point[i]
        values={}
        for poly in polynomials(entries).values():
            for m,k in poly:
                values[f"z{m}_{k}"]=prod((gains[j] for j in range(ng) if m>>j&1),start=Fraction(1))
        for s in range(1,1<<n):
            resident=[j for j in range(n) if s>>j&1]
            face,_=prior["equilibrium"](mat,r,resident)
            for j in resident:
                u=face[j]/point[j]
                values[f"u{s}_{j}"]=u
                for i in range(n):
                    mask=entries[i][j][1]
                    if mask:
                        g=mask.bit_length()-1
                        values[f"v{s}_{g}"]=gains[g]*u
        if pivot == "ratio-unit":
            from invasion_ratios import ratio_query
            q = ratio_query(pattern, True, "qvu")
        else:
            q=hybrid_query(pattern,True,1,"quvsz")
        eq=[f"(assert (= {name} (/ {a.numerator} {a.denominator})))" for name,a in values.items()]
        return q.replace("(check-sat)","\n".join([*eq,"(check-sat)"]))
    n = len(mat)
    tree, _ = setup(pattern)
    weights = [None] * n
    weights[0] = Fraction(1)
    while any(v is None for v in weights):
        for i in range(n):
            for j in range(n):
                if i == j or not mat[i][j] or tree[i][j][1]:
                    continue
                a = Fraction(abs(mat[i][j]), -mat[i][i])
                if weights[j] is not None:
                    weights[i] = a * weights[j]
                elif weights[i] is not None:
                    weights[j] = weights[i] / a
    point, _ = prior["equilibrium"](mat, r, range(n))
    y = [v / w for v, w in zip(point, weights)]
    values = {f"x{i}": y[i] / y[-1] for i in range(n-1)}
    for i in range(n):
        for j in range(n):
            _, mask = tree[i][j]
            if mask:
                values[f"g{mask.bit_length()-1}"] = (
                    Fraction(abs(mat[i][j]), -mat[i][i]) * weights[j] / weights[i])
    if pivot:
        # Actual monomials on the same tree normalization used by the relaxed
        # arithmetic. The remaining variables represent formal basis values.
        values[f"x{n-1}"]=Fraction(1)
        monomials={m for poly in polynomials(tree).values() for m in poly}
        values={f"z{m}_{k}":values[f"x{k}"] * prod(values[f"g{j}"] for j in range(m.bit_length())
                                                   if m & (1<<j)) for m,k in monomials}
    add = "\n".join(f"(assert (= {v} (/ {a.numerator} {a.denominator})))"
                    for v, a in values.items())
    query=basis_query(pattern,"vd") if pivot else smt_query(pattern)
    return query.replace("(check-sat)", add + "\n(check-sat)")


def fixed_control(pattern, pivot=False):
    prior = run_path(str(HERE.parent / "counterexample" / "verify.py"))
    if pattern == SIX:
        return fixed_parameter_query(prior["A"], prior["R"], pivot)
    if pattern == MOTIFS[0]:
        return fixed_parameter_query(prior["CONTROL"], [1, 3, 3, 1, -2], pivot)
    for record in json.loads((HERE / "witnesses-pruned.json").read_text()):
        if NEW_OBSTRUCTIONS[record["sample"]] == pattern:
            return fixed_parameter_query(record["A"], record["r"], pivot)
    raise ValueError("Unknown fixed-parameter control.")


def encoded_query(pattern, mode, encoding):
    if encoding == "fixed-ratio":
        return fixed_control(pattern, "ratio-unit")
    if encoding in ("unitratio_qu_strict", "unitratio2_qu_strict") and mode == "exact":
        from invasion_ratio_wedges import exact_unit_query
        return exact_unit_query(pattern, encoding.startswith("unitratio2_"))
    if encoding in ("wedgeratio0_strict", "wedgeratio1_strict", "wedgeratio2_strict", "wedgeratio3_strict"):
        from invasion_ratio_wedges import wedge_query
        if mode not in ("exact", "subpatterns"):
            raise ValueError("Unsupported coefficient mode")
        return wedge_query(pattern, mode == "subpatterns", int(encoding[10]))
    if encoding in ("ratio_q_strict", "ratio_qu_strict", "ratio_qvu_strict", "ratio2_q_strict", "ratio2_qv_strict"):
        from invasion_ratios import ratio_query
        if mode not in ("exact", "subpatterns"):
            raise ValueError("Unsupported ratio coefficient mode: " + mode)
        methods = encoding.split("_")[1]
        return ratio_query(pattern, mode == "subpatterns", methods, encoding.startswith("ratio2_"))
    if encoding in ("fixed","fixed-pivot","fixed-unit"):
        return fixed_control(pattern, "unit" if encoding=="fixed-unit" else encoding=="fixed-pivot")
    if mode not in ("exact", "subpatterns"):
        raise ValueError("Unknown coefficient mode: " + mode)
    if encoding in ("hybrid0q_strict", "hybrid1q_strict", "hybrid1qv_strict",
                    "hybrid0qu_strict", "hybrid1qaz_strict", "hybrid1quvs_strict",
                    "hybrid1quvsz_strict"):
        from invasion_hybrid import hybrid_query
        return hybrid_query(pattern, mode == "subpatterns", int(encoding[6]),
                            encoding[7:].removesuffix("_strict"))
    if encoding in PIVOT_ENCODINGS:
        return basis_query(pattern, PIVOT_ENCODINGS[encoding], subpatterns=(mode == "subpatterns"))
    if encoding in ("schur0q_strict","schur1qv_strict"):
        from invasion_schur import schur_query
        return schur_query(pattern, mode=="subpatterns", encoding=="schur1qv_strict")
    kind = encoding.removesuffix("_strict")
    if kind in ("dominance0", "dominance1", "dominance2") and encoding.endswith("_strict") and mode == "exact":
        return pivot_query(pattern, int(kind[len("dominance"):]), prune=True, row_dominance=True)
    if kind.startswith(("shared_", "sharedall_")) and encoding.endswith("_strict") and mode == "exact":
        indices = kind.split("_")
        if len(indices) == 4:
            degree, a, b = map(int, indices[1:])
            if 0 <= degree <= 3:
                return pivot_query(pattern, degree, prune=True, shared_driver=(a,b),
                                   restrict_all_faces=kind.startswith("sharedall_"))
        raise ValueError("Invalid shared-driver certificate encoding.")
    if kind.startswith("prunedanchor") and encoding.endswith("_strict"):
        degree = int(kind[len("prunedanchor"):])
        if 0 <= degree <= 3:
            return pivot_query(pattern, degree, subpatterns=(mode == "subpatterns"), prune=True)
    if kind == "prunedpath2" and encoding.endswith("_strict"):
        return itinerary_query(pattern, 2, subpatterns=(mode == "subpatterns"), prune=True)
    if encoding.endswith("_strict") and kind in ("itinerary0", "itinerary1", "itinerary2", "itinerary3"):
        return itinerary_query(pattern, int(kind[len("itinerary"):]), subpatterns=(mode == "subpatterns"))
    if encoding.endswith("_strict") and kind in ("anchor0", "anchor1", "anchor2"):
        return pivot_query(pattern, int(kind[len("anchor"):]), subpatterns=(mode == "subpatterns"))
    if encoding.endswith("_strict") and kind in ("gain1", "gain2", "gain3"):
        return gain_query(pattern, int(kind[4:]), subpatterns=(mode == "subpatterns"))
    if kind not in ("equilibrium", "intrinsic", "linear0", "linear1", "linear2"):
        raise ValueError("Unknown certificate encoding: " + encoding)
    return smt_query(pattern, include_subpatterns=(mode == "subpatterns"),
                     linear_relaxation=encoding.startswith("linear"),
                     intrinsic=encoding.startswith("intrinsic"),
                     scale_level=int(encoding[6]) if encoding.startswith("linear") else 0,
                     strict_gain=encoding.endswith("_strict"))


def verify_case(job):
    pattern, mode, encoding, core, expected, executable, use_cvc5, timeout = job
    query = encoded_query(pattern, mode, encoding)
    if core:
        from invasion_ratios import restrict_assertions
        query = restrict_assertions(query, core)
    if executable:
        answer = z3_answer(executable, query, timeout)
        require(answer == expected, ("Z3", pattern, answer, expected))
    if use_cvc5:
        answer = cvc5_answer(query, timeout)
        require(answer == expected, ("cvc5", pattern, answer, expected))
    return expected + " " + pattern


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--z3", help="path to the z3 executable")
    parser.add_argument("--cvc5", action="store_true", help="use proof-checking cvc5 Python bindings")
    parser.add_argument("--timeout", type=int, default=180, help="per query, in seconds")
    parser.add_argument("--workers", type=int, default=1, help="number of independent solver processes")
    parser.add_argument("--table", action="append", choices=CERTIFICATE_TABLES,
                        help="restrict replay to the named repository table; repeatable")
    args = parser.parse_args()
    exact_controls()
    print("All exact support numerators match rational equilibrium solves.", flush=True)
    if not (args.cvc5 or args.z3):
        return
    independent = StringIO()
    with redirect_stdout(independent):
        flower_query()
    if args.z3:
        require(z3_answer(args.z3, independent.getvalue(), args.timeout) == "unsat",
                "Z3 did not certify the direct flower formula.")
    if args.cvc5:
        require(cvc5_answer(independent.getvalue(), args.timeout) == "unsat",
                "cvc5 did not certify the direct flower formula.")
    print("The independently derived flower query is unsatisfiable.", flush=True)
    cases = [(p, "exact", enc, "", "sat") for p in [SIX, MOTIFS[0], *NEW_OBSTRUCTIONS.values()]
             for enc in ("fixed","fixed-pivot","fixed-unit","fixed-ratio")]
    for name in (args.table or CERTIFICATE_TABLES):
        with (HERE / name).open() as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                cases.append((row["pattern"], row["mode"], row["encoding"], row.get("core", ""), "unsat"))
    jobs = [(*case, args.z3, args.cvc5, args.timeout) for case in cases]
    if args.workers == 1:
        for job in jobs:
            print(verify_case(job), flush=True)
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for answer in pool.map(verify_case, jobs):
                print(answer, flush=True)


if __name__ == "__main__":
    main()
