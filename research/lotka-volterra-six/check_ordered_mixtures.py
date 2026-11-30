"""Regenerate the itinerary scopes and verify each ordered-mixture query in Z3 and cvc5."""
import argparse
import csv
import json
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_invasion import cvc5_answer, z3_answer
from check_scoped_portfolios import pattern_from_masks
from covariance_growth import CovarianceGrowth
from condensed_cycles import single_gain_repels
from principal_signs import PrincipalSigns
from mixture_elimination import MixtureElimination, check_mixtures
from ordered_mixtures import ordered_query
from pair_cycle import PairCycle
from witness_faces import equilibrium

HERE = Path(__file__).resolve().parent


class FastRules(MixtureElimination):
    def __init__(self, pattern):
        super().__init__(pattern)
        self.covariance = CovarianceGrowth(pattern)
        self.pairs = PairCycle(pattern)
        self.signs = PrincipalSigns(pattern)
        self.active_record = lru_cache(160)(self.active_record)

    def active_record(self, vertices, record):
        """Every positively weighted support is itself a feasible positive resident basis."""
        scope, high, low = record
        resident = tuple(old | sum(1 << (s ^ (1 << i)) for s in vertices if s >> i & 1)
                         for i,old in enumerate(high))
        anchor = scope | sum(1 << s for s in vertices)
        if resident == tuple(high):
            return anchor,tuple(high),tuple(low)
        propagated = self.signs.propagate(resident,low)
        return (anchor,*map(tuple,propagated)) if propagated is not None else None

    def excludes(self, vertices, record):
        _, high, low = record
        if self.covariance.excludes(vertices,high,low):
            return True
        if super().excludes(vertices,record):
            return True
        if self.pairs.mixture_repels(vertices,high,low) or single_gain_repels(self.pairs,vertices,high,low):
            return True
        scope = record[0]
        initial = (scope,tuple(high),tuple(low))
        active = self.active_record(vertices,initial)
        if active is None:
            return True
        if active == initial:
            return False
        _,h,l = active
        return (self.covariance.excludes(vertices,h,l) or super().excludes(vertices,active)
                or self.pairs.mixture_repels(vertices,h,l) or single_gain_repels(self.pairs,vertices,h,l))


class OrderReplay:
    def __init__(self, pattern, executable, seconds, extra, projections, removed, fast, logs=False):
        self.pattern, self.executable, self.seconds, self.extra = pattern, executable, seconds, extra
        self.projections = projections
        self.fast = fast
        self.logs = logs
        self.removed = set(removed)
        self.filtered = set()
        self.used, self.hints = set(), {}
        self.queries = 0

    def admits_record(self, index, record):
        if index not in self.removed:
            return True
        cycle = record[0]
        nodes = tuple(s for s in range(1,63) if cycle >> s & 1)
        query = ordered_query(self.pattern,nodes,record,extra=True,feasibility_only=True)
        self.require_unsat(query,index,nodes)
        self.filtered.add(index)
        return False

    def check(self, index, vertices, record):
        query = ordered_query(self.pattern,vertices,record,self.extra,self.projections)
        candidates = [query]
        active = self.fast.active_record(vertices,(record[0],tuple(record[1]),tuple(record[2])))
        if active is None:
            return True
        if active != (record[0],tuple(record[1]),tuple(record[2])):
            candidates.append(ordered_query(self.pattern,vertices,active,self.extra,self.projections))
        for candidate in candidates:
            if z3_answer(self.executable,candidate,self.seconds) == "unsat":
                other = cvc5_answer(candidate,self.seconds)
                if other != "unsat":
                    raise ValueError(f"Ordered-mixture cvc5 returned {other} at {index} on {vertices}")
                self.queries += 1
                return True
        if self.logs:
            # The logarithmic witness operates on positive coordinates and
            # guarded nonzero differences of the physical nodes and their mean.
            query = ordered_query(self.pattern,vertices,record,False,True,log_scales=True)
            self.require_unsat(query,index,vertices)
            return True
        raise ValueError(f"No verified ordered-mixture refutation at {index} on {vertices}")

    def require_unsat(self, query, index, vertices):
        answers = (z3_answer(self.executable,query,self.seconds),cvc5_answer(query,self.seconds))
        if answers != ("unsat","unsat"):
            raise ValueError(f"Ordered-mixture solvers returned {answers} at {index} on {vertices}")
        self.queries += 1


class ReportedRules(FastRules):
    """Show the same component checks used by the full replay for an individual class."""

    def check_component(self, mask, record, conditional, index):
        before = conditional.queries
        super().check_component(mask, record, conditional, index)
        faces = [s for s in range(1, 63) if mask >> s & 1]
        print(f"Record {index}: faces {faces}, {2**len(faces)-1} nonempty subsets, "
              f"{conditional.queries-before} two-solver queries", flush=True)


def verify(job, *, show_components=False):
    a,b,field,z3,seconds,extra,projections,removed,*options = job
    pattern = pattern_from_masks(a,b)
    if not field or field == "LIMIT" or canonical_masks(pattern.split("/")) != (a,b):
        raise ValueError("Incomplete itinerary enumeration or noncanonical case")
    fast = ReportedRules(pattern) if show_components else FastRules(pattern)
    order = OrderReplay(pattern,z3,seconds,extra,projections,removed,fast,*options)
    check_mixtures(pattern,field,order,fast,order.admits_record)
    if order.filtered != order.removed:
        raise ValueError("Invalid or unused cycle-feasibility hint")
    return a,b,order.queries


def controls(z3,seconds):
    example = next(r for r in json.loads((HERE/"witnesses-pruned.json").read_text()) if r["sample"] == "N1")
    a = [list(map(Fraction,row)) for row in example["A"]]
    r = list(map(Fraction,example["r"]))
    pattern = "/".join("".join("+" if x>0 else "-" if x<0 else "0" for x in row) for row in a)
    vertices = tuple(example["cycle"])
    scope = sum(1<<s for s in vertices)
    high,low = [0]*6,[0]*6
    for s in range(63):
        _,growth = equilibrium(a,r,[i for i in range(6) if s>>i&1])
        for i,v in enumerate(growth):
            if not s>>i&1:
                (high if v>0 else low)[i] |= 1<<s
    if FastRules(pattern).excludes(vertices,(scope,tuple(high),tuple(low))):
        raise ValueError("An active-support rule excluded the exact attracting control")
    diag = "/".join("".join("-" if i==j else "0" for j in range(6)) for i in range(6))
    for query,wanted in [(ordered_query(pattern,vertices,(scope,high,low),True,True),"sat"),
                         (ordered_query(pattern,vertices,(scope,high,low),extra=True,feasibility_only=True),"sat"),
                         (ordered_query(pattern,vertices,(scope,high,low),projections=True,log_scales=True),"sat"),
                         (ordered_query(diag,(1,2),(6,[0]*6,[0]*6)),"unsat")]:
        answers = (z3_answer(z3,query,seconds),cvc5_answer(query,seconds))
        if answers != (wanted,wanted):
            raise ValueError(f"Expected ordered-mixture control {wanted}, got {answers}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--scope-command",required=True,nargs="+")
    p.add_argument("--z3",required=True)
    p.add_argument("--seconds",type=int,default=30)
    p.add_argument("--workers",type=int,default=1)
    p.add_argument("--case", metavar="SUPPORT:NEGATIVE", help="replay one canonical hexadecimal key")
    args = p.parse_args()
    with (HERE/"ordered-mixture-proofs.tsv").open(encoding="ascii") as f:
        admitted = [(int(r["support_hex"],16),int(r["negative_hex"],16),r["extra_nodes"],r["projected_means"],r["excluded_cycles"],r.get("log_scales","0"))
                    for r in csv.DictReader(f,delimiter="\t")]
    keys = [(a,b) for a,b,_,_,_,_ in admitted]
    with (HERE/"ordered-mixtures.tsv").open(encoding="ascii") as f:
        reader = csv.DictReader(f,delimiter="\t")
        if reader.fieldnames != ["support_hex","negative_hex"]:
            raise ValueError("Expected a two-column canonical lookup")
        lookup = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in reader]
    if lookup != keys or not keys or keys != sorted(set(keys)) or any(v not in ("0","1") for _,_,e,p,_,l in admitted for v in (e,p,l)):
        raise ValueError("Malformed ordered-mixture manifest")
    settings = {}
    for a,b,extra,projected,field,logs in admitted:
        removed = tuple(map(int,field.split(","))) if field else ()
        if tuple(sorted(set(removed))) != removed or any(i < 0 for i in removed):
            raise ValueError("Invalid excluded cycle indices")
        settings[a,b] = (extra=="1",projected=="1",removed,logs=="1")
    if args.case:
        requested = {f"{a:x}:{b:x}": (a,b) for a,b in keys}.get(args.case.lower())
        if requested is None:
            p.error(f"unknown ordered-mixture key {args.case}")
        keys = [requested]
    controls(args.z3,args.seconds)
    with tempfile.TemporaryDirectory() as tmp:
        inp = Path(tmp)/"cases.tsv"
        inp.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys),encoding="ascii")
        result = subprocess.run([*args.scope_command,"portfolio-closure",str(inp),str(args.workers),"120000"],
                                capture_output=True,text=True,check=True)
    rows = [(int(r["support_hex"],16),int(r["negative_hex"],16),r["cycle_support_masks"])
            for r in csv.DictReader(result.stdout.splitlines(),delimiter="\t")]
    if sorted((a,b) for a,b,_ in rows) != keys:
        raise ValueError("Path enumeration returned different case keys")
    jobs = [(a,b,field,args.z3,args.seconds,*settings[a,b]) for a,b,field in rows]
    if args.case:
        verified = [verify(jobs[0], show_components=True)]
    else:
        with ProcessPoolExecutor(max_workers=args.workers) as workers:
            verified = list(workers.map(verify,jobs))
    noun = "case" if len(verified) == 1 else "cases"
    print(f"Reproduced {len(verified)} ordered-mixture {noun}, {sum(q for _,_,q in verified)} "
          "two-solver UNSAT queries, and the control systems.")


if __name__ == "__main__":
    main()
