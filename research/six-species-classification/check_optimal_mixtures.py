"""Regenerate rooted components and test every possible optimal saturated mixture."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits
from check_invasion import cvc5_answer, z3_answer
from check_ordered_mixtures import FastRules, OrderReplay
from check_scoped_portfolios import pattern_from_masks
from mixture_elimination import check_mixtures
from optimal_mixtures import optimal_query
from optimal_charts import chart_query, pivot_signs
from size_biased import size_biased_query
from witness_faces import determinant, equilibrium

HERE = Path(__file__).resolve().parent


class OptimalRules(FastRules):
    def excludes(self, vertices, record):
        # CarathÃ©odory on the five-dimensional price hyperplane.
        return len(vertices) > 6 or super().excludes(vertices,record)


class OptimalReplay(OrderReplay):
    def __init__(self, pattern, executable, seconds, removed, fast, default, hints):
        super().__init__(pattern,executable,seconds,False,True,removed,fast)
        self.default = default
        self.hints = hints

    def check(self, index, vertices, record):
        initial = record[0],tuple(record[1]),tuple(record[2])
        inferred = self.fast.active_record(vertices,initial)
        if inferred is None:
            return True
        key = index,vertices
        mode,digest = self.hints.get(key,(self.default,None))
        if mode == "size":
            query = size_biased_query(self.pattern,vertices,inferred)
        elif mode == "optimal":
            query = optimal_query(self.pattern,vertices,inferred)
        elif mode in ("columns","principal"):
            query = chart_query(self.pattern,vertices,inferred,principal=mode=="principal")
        else:
            raise ValueError(f"Unknown optimal-mixture test {mode}")
        if digest is not None:
            if sha256(query.encode("ascii")).hexdigest() != digest:
                raise ValueError(f"Optimal-mixture formula changed at {index} on {vertices}")
            self.used.add(key)
        self.require_unsat(query,index,vertices)
        return True


def verify(job):
    a,b,field,removed,z3,seconds,default,hints = job
    pattern = pattern_from_masks(a,b)
    if not field or field == "LIMIT" or canonical_masks(pattern.split("/")) != (a,b):
        raise ValueError("Incomplete enumeration or noncanonical class")
    fast = OptimalRules(pattern)
    audit = OptimalReplay(pattern,z3,seconds,removed,fast,default,hints)
    check_mixtures(pattern,field,audit,fast,audit.admits_record)
    if audit.filtered != set(removed):
        raise ValueError("Unused feasibility exclusion")
    return a,b,audit.queries


def check_rational_pivots(matrix,pattern):
    """Compare every signed chart coefficient to the exact N1 determinant ratio."""
    units = [[int(i==j) for j in range(6)] for i in range(6)]
    stacked = units + matrix
    for basis in range(64):
        q = [stacked[6+j if basis >> j & 1 else j] for j in range(6)]
        denominator = determinant(q)
        if denominator == 0:
            raise ValueError("Singular basis in the rational pivot control")
        allowed = pivot_signs(pattern,basis)
        for i in range(6):
            target = stacked[i if basis >> i & 1 else 6+i]
            for j in range(6):
                numerator = determinant(q[:j]+[target]+q[j+1:])
                product = numerator*denominator
                if (int(product>0)-int(product<0)) not in allowed[i,j]:
                    raise ValueError(f"Wrong rational pivot sign at basis {basis}, row {i}, column {j}")


def check_one_arc_slice():
    base = pattern_from_masks(0x762908420,0x700100420).split("/")
    extended = pattern_from_masks(0x7618a2210,0x641020200).split("/")
    permutation = (2,1,0,4,3,5)
    if base[1][0] != "0":
        raise ValueError("Expected an open coefficient in row 2, column 1")
    positive = base.copy()
    positive[1] = "+" + positive[1][1:]
    if any(positive[i][j] != extended[permutation[i]][permutation[j]]
           for i in range(6) for j in range(6)):
        raise ValueError("Incorrect relabelling of the positive one-arc extension")
    negative = base.copy()
    negative[1] = "-" + negative[1][1:]
    cycle = (0,1,4,5)
    signs = "".join(negative[j][i] for i,j in zip(cycle,cycle[1:]+cycle[:1]))
    if signs != "--++":
        raise ValueError("Wrong sign sequence for the negative one-arc extension")


def controls(z3,seconds):
    check_one_arc_slice()
    row = next(r for r in json.loads((HERE/"witnesses-pruned.json").read_text())
               if r["sample"] == "N1")
    a = [list(map(Fraction,line)) for line in row["A"]]
    r = list(map(Fraction,row["r"]))
    pattern = "/".join("".join("+" if v>0 else "-" if v<0 else "0" for v in line) for line in a)
    check_rational_pivots(a,pattern)
    active = tuple(sorted(row["cycle"]))
    high,low = [0]*6,[0]*6
    for s in range(63):
        _,growth = equilibrium(a,r,bits(s))
        for i,y in enumerate(growth):
            if not s >> i & 1:
                (high if y>0 else low)[i] |= 1 << s
    scope = sum(1<<s for s in active)
    diag = "/".join("".join("-" if i==j else "0" for j in range(6)) for i in range(6))
    tests = [(optimal_query(pattern,active,(scope,high,low)),"sat"),
             (chart_query(pattern,active,(scope,high,low),principal=True),"sat"),
             (optimal_query(diag,(1,2),(6,[0]*6,[0]*6)),"unsat")]
    for query,result in tests:
        answers = z3_answer(z3,query,seconds),cvc5_answer(query,seconds)
        if answers != (result,result):
            raise ValueError(f"Expected {result} for the control, got {answers}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",required=True,nargs="+")
    parser.add_argument("--z3",required=True)
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--seconds",type=int,default=60)
    parser.add_argument("--case",help="Check one canonical support_hex:negative_hex pair")
    args = parser.parse_args()
    controls(args.z3,args.seconds)
    with (HERE/"optimal-mixture-proofs.tsv").open(encoding="ascii") as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    keys = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in rows]
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected numerically sorted unique proof settings")
    with (HERE/"optimal-mixtures.tsv").open(encoding="ascii") as f:
        lookup = csv.DictReader(f,delimiter="\t")
        if lookup.fieldnames != ["support_hex","negative_hex"] or keys != [
                (int(r["support_hex"],16),int(r["negative_hex"],16)) for r in lookup]:
            raise ValueError("Canonical lookup differs from proof settings")
    omitted,defaults = {},{}
    for key,row in zip(keys,rows):
        value = row["excluded_cycles"]
        ids = () if value == "-" else tuple(map(int,value.split(",")))
        if ids != tuple(sorted(set(ids))) or any(k<0 for k in ids):
            raise ValueError("Invalid feasibility exclusion")
        omitted[key] = ids
        defaults[key] = row["default"]
        if defaults[key] not in ("optimal","size"):
            raise ValueError("Invalid default optimal-mixture test")
    hints = {key:{} for key in keys}
    with (HERE/"optimal-mixture-strata.tsv").open(encoding="ascii") as file:
        for row in csv.DictReader(file,delimiter="\t"):
            key = int(row["support_hex"],16),int(row["negative_hex"],16)
            root = int(row["root_index"])
            vertices = tuple(map(int,row["active_supports"].split(",")))
            mode,digest = row["method"],row["query_sha256"]
            if (key not in hints or root < 0 or not vertices or len(vertices)>6
                    or vertices != tuple(sorted(set(vertices))) or any(v not in range(1,63) for v in vertices)
                    or (root,vertices) in hints[key] or mode not in ("optimal","size","columns","principal")
                    or mode == defaults[key] or len(digest)!=64 or any(c not in "0123456789abcdef" for c in digest)):
                raise ValueError("Invalid duplicate, redundant, or malformed stratum setting")
            hints[key][root,vertices] = mode,digest
    if args.case is not None:
        try:
            selected = tuple(int(value,16) for value in args.case.split(":"))
        except ValueError:
            parser.error("--case expects two hexadecimal masks separated by a colon")
        if selected not in hints:
            parser.error("This pair does not occur in the optimal-mixture lookup")
        keys = [selected]
    with tempfile.TemporaryDirectory() as tmp:
        inp = Path(tmp)/"classes.tsv"
        inp.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys),encoding="ascii")
        run = subprocess.run([*args.scope_command,"portfolio-closure",str(inp),str(args.workers),"120000"],
                             text=True,capture_output=True,check=True)
    generated = [(int(r["support_hex"],16),int(r["negative_hex"],16),r["cycle_support_masks"])
                 for r in csv.DictReader(run.stdout.splitlines(),delimiter="\t")]
    if sorted((a,b) for a,b,_ in generated) != keys:
        raise ValueError("Scanner returned a different case set")
    jobs = [(a,b,field,omitted[a,b],args.z3,args.seconds,defaults[a,b],hints[a,b])
            for a,b,field in generated]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        results = list(pool.map(verify,jobs))
    print(f"Reproduced {len(results)} optimal-mixture cases, {sum(n for _,_,n in results)} "
          "two-solver refutations, and the control systems.")


if __name__ == "__main__":
    main()
