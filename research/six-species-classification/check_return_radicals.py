"""Replay endpoint zero rates and Cauchy-Schwarz certificates for sharp species rings."""
import argparse
import csv
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_endpoint_growth import bits, candidate_edges, containing_component, has_spanning_cycle
from check_ordered_mixtures import FastRules
from check_scoped_portfolios import pattern_from_masks
from check_weighted_returns import read_proofs
from comparison_growth import ComparisonGrowth
from condensed_cycles import single_gain_repels
from polynomial_discriminants import all_principal
from principal_signs import PrincipalSigns
from ring_radicals import mixed_radicals, verify_ring
from row_dual import parse_scope_field


HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def formal_supports(vertices, residents, high, low):
    """Algebraically place zero-rate outsiders into a resident equation block."""
    enlarged = {s:s for s in vertices}
    for i in bits(residents):
        missing = [s for s in vertices if not s >> i & 1]
        if len(missing) <= 1 or all(low[i] >> s & 1 for s in missing):
            if any(high[i] >> s & 1 for s in missing):
                return None
            for s in missing:
                enlarged[s] |= 1 << i
    formal = tuple(sorted(set(enlarged.values())))
    if 63 in formal:
        # Full zero growth forces equality with z>0. The point on its original
        # proper face has an absent coordinate, which gives a contradiction.
        return None
    new_high, new_low = [0]*6, [0]*6
    for s,t in enlarged.items():
        for i in range(6):
            if t >> i & 1:
                continue
            if high[i] >> s & 1:
                new_high[i] |= 1 << t
            if low[i] >> s & 1:
                new_low[i] |= 1 << t
    if any(a & b for a,b in zip(new_high,new_low)):
        return None
    return formal, new_high, new_low


class ReturnRules:
    def __init__(self, pattern, ring, pivot):
        self.pattern = pattern
        self.allocations = verify_ring(pattern, ring, *pivot) if ring else 0
        self.fast = FastRules(pattern)
        self.comparison = ComparisonGrowth(pattern)
        prior = self.fast.pairs.repels
        # The additional ring was verified before it enters any closure test.
        self.fast.pairs.repels = lru_cache(None)(lambda cycle: cycle == ring or prior(cycle))
        self.ordinary = lru_cache(None)(self.fast.excludes)
        self.unconditional = lru_cache(None)(lambda v: len(v) <= 6 and all_principal(pattern, v)[0])
        self.formal_calls = 0

    def excludes(self, vertices, residents, root):
        if self.ordinary(vertices,root) or self.comparison.excludes(vertices,residents,*root[1:]):
            return True
        signs = self.fast.active_record(vertices,root)
        if signs is None:
            return True
        result = formal_supports(vertices,residents,*signs[1:])
        if result is None:
            return True
        enlarged, high, low = result
        if enlarged == vertices:
            return False
        # Newly inserted indices have zero abundance and zero growth. They are
        # used only in inverse-block identities, never in a positive resident test.
        self.formal_calls += 1
        solver = self.fast.pairs
        return (solver.mixture_repels(enlarged,high,low)
                or single_gain_repels(solver,enlarged,high,low)
                or self.unconditional(enlarged))


def verify_root(rules, root, records, marked):
    """Replay one root against its specified set of possible recurrent records."""
    strata = 0
    scope, high, low = root
    edges = candidate_edges(scope,high,low)
    require(has_spanning_cycle(scope,edges) and marked <= {s|t for s,t in edges},
            "Invalid marked edge union")
    require(not has_spanning_cycle(scope,{(s,t) for s,t in edges if s|t not in marked}),
            "A spanning cycle avoids all marked edges")
    vertices = tuple(sorted(containing_component(root,records)))
    for size in range(1,len(vertices)+1):
        for active in combinations(vertices,size):
            for residents in sorted(marked):
                require(rules.excludes(active,residents,root),
                        f"Open return mixture at {active}, protected union {residents}")
                strata += 1
    return strata


def verify(key, field, branches, ring, pivot):
    pattern = pattern_from_masks(*key)
    require(canonical_masks(pattern.split("/")) == key and field and field != "LIMIT",
            "Noncanonical key or incomplete cycle enumeration")
    propagation = PrincipalSigns(pattern)
    records = {}
    for index,(scope,high,low) in enumerate(parse_scope_field(field)):
        signs = propagation.propagate(high,low)
        if signs is None:
            continue
        nodes = bits(scope)
        require(nodes and all(s in range(1,63) for s in nodes) and reduce(or_,nodes) == 63,
                "A proper-facet cycle remains")
        records[index] = (scope,*map(tuple,signs))
    require(records and set(branches) == set(records), "Root roster mismatch")
    rules = ReturnRules(pattern,ring,pivot)
    strata = 0
    for index,root in records.items():
        strata += verify_root(rules,root,records.values(),branches[index])
    return len(records), strata, rules.formal_calls, rules.allocations


def controls():
    # An unprotected outsider with a weakly negative rate must stay outside.
    high,low = [0]*6,[0]*6
    low[0] = 1 << 2
    require(formal_supports((2,3),0,high,low)[0] == (2,3), "Unprotected zero control failed")
    require(formal_supports((2,3),1,high,low)[0] == (3,), "Protected zero control failed")
    high[0] = 1 << 2
    require(formal_supports((2,3),1,high,[0]*6) is None, "Strict endpoint sign control failed")
    # Here the product of the two crossings is 16 while the exact bound is 4.
    try:
        mixed_radicals([{0:1}]*5 + [{0:4}]*2,2)
    except ValueError:
        return
    raise ValueError("The adverse radical control passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", nargs="+", required=True)
    args = parser.parse_args()
    controls()
    path = HERE/"return-radical-proofs.tsv"
    proofs = read_proofs(path)
    with path.open(encoding="ascii") as stream:
        extras = {}
        for row in csv.DictReader(stream,delimiter="\t"):
            key = int(row["support_hex"],16),int(row["negative_hex"],16)
            ring = tuple(map(int,row["species_ring"].split(","))) if row["species_ring"] else ()
            pivot = (int(row["pivot_edge"]),int(row["pivot_gain"])) if ring else ()
            extras[key] = ring,pivot
    with (HERE/"return-radicals.tsv").open(encoding="ascii") as stream:
        keys = [(int(row["support_hex"],16),int(row["negative_hex"],16))
                for row in csv.DictReader(stream,delimiter="\t")]
    require(keys and keys == sorted(proofs) == sorted(extras), "Proof manifest disagreement")
    with tempfile.TemporaryDirectory() as directory:
        input_path = Path(directory)/"classes.tsv"
        input_path.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in keys),encoding="ascii")
        result = subprocess.run([*args.scope_command,"portfolio-closure",str(input_path),"1","5000000"],
                                check=True,text=True,capture_output=True)
    scanner = list(csv.DictReader(result.stdout.splitlines(),delimiter="\t"))
    require([(int(r["support_hex"],16),int(r["negative_hex"],16)) for r in scanner] == keys,
            "Enumerator class mismatch")
    totals = [0]*4
    for key,row in zip(keys,scanner):
        stats = verify(key,row["cycle_support_masks"],proofs[key],*extras[key])
        totals = [a+b for a,b in zip(totals,stats)]
    print(f"Verified {len(keys)} classes, {totals[0]} roots, {totals[1]} return strata, "
          f"{totals[2]} formal-face tests and {totals[3]} radical term allocations.")


if __name__ == "__main__":
    main()
