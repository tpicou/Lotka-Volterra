"""Replay endpoint growth tests, including every path, support stratum and signed anchor."""
import argparse
import csv
from functools import lru_cache, reduce
from itertools import combinations, product
import json
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks
from conditional_rate_minors import SignedMinors
from mixture_elimination import MixtureElimination
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field


HERE = Path(__file__).resolve().parent
FULL = 63


def bits(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def candidate_edges(scope, high, low):
    """Each transition of the enumerated root path imposed all these literals."""
    nodes = bits(scope)
    return {(s,t) for s in nodes for t in nodes
            if t & ~s and s | t != FULL
            and all(high[i] >> s & 1 for i in bits(t & ~s))
            and all(low[i] >> t & 1 for i in bits(s & ~t))}


def has_spanning_cycle(scope, edges):
    """An actual simple cycle with precisely the root's nodes would visit each once."""
    nodes = bits(scope)
    start = nodes[0]
    outgoing = {s:tuple(t for t in nodes if (s,t) in edges) for s in nodes}

    @lru_cache(None)
    def walk(s, left):
        if not left:
            return start in outgoing[s]
        return any(walk(t, left ^ (1 << t)) for t in outgoing[s] if left >> t & 1)

    return walk(start, scope ^ (1 << start))


def containing_component(root, records):
    scope, high, low = root
    compatible = [s for s,h,l in records if not any(a & b for a,b in zip(high,l))
                  and not any(a & b for a,b in zip(low,h))]
    current = scope
    while True:
        enlarged = reduce(or_, (s for s in compatible if current & s), current)
        if enlarged == current:
            return bits(current)
        current = enlarged


def check_cofactor(solver, vertices, residents, hint):
    rows = tuple(hint["rows"])
    columns = tuple(hint["columns"])
    orientation = hint["orientation"]
    strict = hint["strict"]
    if (orientation not in (-1,1) or len(rows) != len(columns)+1 or not rows
            or tuple(sorted(set(rows))) != rows or any(i not in range(6) for i in rows)
            or tuple(sorted(set(columns))) != columns or not set(columns) <= set(vertices)
            or strict not in set(vertices)-set(columns)):
        raise ValueError("Malformed endpoint cofactor")
    for k,i in enumerate(rows):
        # The average in a resident row must be exactly zero at this endpoint.
        if residents >> i & 1:
            continue
        allowed = solver.signs(rows[:k]+rows[k+1:], columns)
        if any(orientation*(-1)**(k+len(rows)-1)*s < 0 for s in allowed):
            raise ValueError("Possibly negative multiplier on an unprotected growth row")
    for s in vertices:
        if s in columns:
            continue
        sign = orientation*(-1)**sum(t > s for t in columns)
        allowed = {sign*d for d in solver.signs(rows,tuple(sorted((*columns,s))))}
        if not allowed <= {0,1} or (s == strict and allowed != {1}):
            raise ValueError("Endpoint cofactor does not separate the active stratum")


def check_stratum(pattern, root, vertices, residents, entry):
    scope, high, low = root
    anchor = entry["anchor"]
    if anchor not in range(64) or (anchor != FULL and not scope >> anchor & 1):
        raise ValueError("Signed expansion requires a feasible anchor")
    unknown = [i for i in bits(FULL ^ anchor) if not (high[i] | low[i]) >> anchor & 1]
    negative = sum(1 << i for i in bits(FULL ^ anchor) if low[i] >> anchor & 1)
    expected = {negative | sum(t << i for i,t in zip(unknown,assignment))
                for assignment in product((0,1),repeat=len(unknown))}
    choices = entry["choices"]
    if len(choices) != len(expected) or {choice["flip"] for choice in choices} != expected:
        raise ValueError("Incomplete split on positive or nonpositive anchor sources")
    for choice in choices:
        high_case, low_case = list(high), list(low)
        for i in unknown:
            (low_case if choice["flip"] >> i & 1 else high_case)[i] |= 1 << anchor
        signed = SignedMinors(pattern, high_case, low_case, dict(choice, anchor=anchor))
        check_cofactor(signed, vertices, residents, choice)


def verify(certificate, field):
    graph = int(certificate["support_hex"],16)
    negative = int(certificate["negative_hex"],16)
    pattern = pattern_from_masks(graph, negative)
    if canonical_masks(pattern.split("/")) != (graph,negative):
        raise ValueError("Noncanonical pattern")
    raw = parse_scope_field(field)
    signs = PrincipalSigns(pattern)
    live = {}
    for index,(scope,high,low) in enumerate(raw):
        surviving = signs.propagate(high,low)
        if surviving is None:
            continue
        if not scope or any(s not in range(1,FULL) for s in bits(scope)):
            raise ValueError("Invalid cycle support")
        if reduce(or_,bits(scope)) != FULL:
            raise ValueError("Unexcluded proper-facet cycle")
        live[index] = (scope,*surviving)
    branches = certificate["branches"]
    if not live or len(branches) != len(live) or {b["cycle"] for b in branches} != set(live):
        raise ValueError("Incomplete root coverage")
    mixture = MixtureElimination(pattern)
    proof_count = 0
    for branch in branches:
        root = live[branch["cycle"]]
        scope, high, low = root
        ambient = containing_component(root, live.values())
        edges = candidate_edges(scope, high, low)
        if not has_spanning_cycle(scope, edges):
            raise ValueError("Input literals did not reproduce a spanning cycle")
        unions = {s|t for s,t in edges}
        blocked = set()
        for entry in branch["blocked"]:
            residents = entry["residents"]
            if residents in blocked or residents not in unions:
                raise ValueError("Invalid or duplicate blocked endpoint")
            blocked.add(residents)
            hints = {tuple(h["active"]):h for h in entry["hints"]}
            if len(hints) != len(entry["hints"]):
                raise ValueError("Duplicate active stratum")
            for size in range(1,len(ambient)+1):
                for vertices in combinations(ambient,size):
                    if vertices in hints:
                        check_stratum(pattern,root,vertices,residents,hints.pop(vertices))
                        proof_count += 1
                    elif not mixture.excludes(vertices,root):
                        raise ValueError(f"Unexcluded growth mixture on {vertices} at endpoint {residents}")
            if hints:
                raise ValueError("Unused endpoint cofactors")
        if has_spanning_cycle(scope, {(s,t) for s,t in edges if s|t not in blocked}):
            raise ValueError("A spanning cycle survives the endpoint tests")
    return len(live), proof_count


def check_control():
    class NegativeRow:
        def signs(self, rows, columns):
            return {-1} if rows else {1}

    proof = dict(rows=[0],columns=[],orientation=-1,strict=2)
    check_cofactor(NegativeRow(), (2,), 1, proof)
    try:
        check_cofactor(NegativeRow(), (2,), 0, proof)
    except ValueError:
        return
    raise ValueError("The control allowed a negative multiplier on an unprotected row")


def run(command, workers, manifest, certificates):
    records = [json.loads(line) for line in certificates.read_text(encoding="ascii").splitlines()]
    keys = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in records]
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected distinct ordered endpoint records")
    with manifest.open(encoding="ascii") as stream:
        expected = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in csv.DictReader(stream,delimiter="\t")]
    if keys != expected:
        raise ValueError("Endpoint manifest and proofs disagree")
    with tempfile.TemporaryDirectory() as tmp:
        filename = Path(tmp)/"input.tsv"
        filename.write_text("".join(f"{g:x}\t{n:x}\n" for g,n in keys),encoding="ascii")
        proc = subprocess.run([*command,"portfolio-closure",str(filename),str(workers),"120000"],
                              text=True,capture_output=True,check=True)
    scanner = list(csv.DictReader(proc.stdout.splitlines(),delimiter="\t"))
    actual = [(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in scanner]
    if actual != keys:
        raise ValueError("Path enumerator returned a different list of classes")
    roots = cofactor_strata = 0
    for certificate, row in zip(records,scanner):
        n,k = verify(certificate,row["cycle_support_masks"])
        roots += n
        cofactor_strata += k
    return len(keys),roots,cofactor_strata


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command",required=True,nargs="+",help="AnchorScopes executable, optionally preceded by mono")
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("--manifest",type=Path,default=HERE/"endpoint-growth.tsv")
    parser.add_argument("--certificates",type=Path,default=HERE/"endpoint-growth.jsonl")
    args = parser.parse_args()
    check_control()
    classes,cycles,strata = run(args.scope_command,args.workers,args.manifest,args.certificates)
    print(f"Verified {classes} endpoint growth certificates, {cycles} rooted cycles and {strata} signed cofactor strata.")
