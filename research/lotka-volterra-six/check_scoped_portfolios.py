"""Regenerate cyclic-support lists and replay the exact portfolio proofs."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import reduce
from fractions import Fraction
import gzip
import json
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from conditional_rate_minors import ConditionalCofactors
from growth_comparisons import GrowthComparisons
from growth_elimination import AnchoredElimination, GrowthElimination
from itinerary_minors import certified_bases
from mixture_elimination import MixtureElimination, check_mixtures
from portfolio_minors import portfolio_minors
from portfolio_repulsion import portfolio_repels
from principal_signs import PrincipalSigns
from triangle_minors import inequalities


HERE = Path(__file__).resolve().parent


def pattern_from_masks(positive_or_negative, negative):
    return "/".join("".join("-" if i == j or negative & (1 << (6*j+i)) else
                            "+" if positive_or_negative & (1 << (6*j+i)) else "0"
                            for j in range(6)) for i in range(6))


def cyclic_groups(cycles):
    """Coarsen potentially overlapping cycles, after ruling out all proper-face cycles."""
    groups = []
    for mask in sorted(set(cycles)):
        vertices = [s for s in range(1,63) if mask >> s & 1]
        if not vertices or sum(1 << s for s in vertices) != mask or reduce(or_,vertices) != 63:
            raise ValueError("Scope contains an invalid or proper-face cycle")
        separate = []
        for group in groups:
            if group & mask:
                mask |= group
            else:
                separate.append(group)
        groups = separate + [mask]
    return sorted(groups)


def literal_groups(pattern, records, work_limit=120000, comparisons=False, elimination=False,
                   minors=False, anchored=False, principal_signs=False):
    """Group only cycles that can share a simultaneous assignment of rate signs."""
    vertices = []
    positive, nonpositive = {}, {}
    triangle_tests = None
    order = GrowthComparisons(pattern) if comparisons else None
    pivot = GrowthElimination(pattern) if elimination else None
    bases = certified_bases(pattern) if minors else None
    signed = AnchoredElimination(pattern) if anchored else None
    signs = PrincipalSigns(pattern) if principal_signs else None
    for record in records:
        scope, high, low = record.split(":")
        scope = int(scope,16)
        supports = [s for s in range(1,63) if scope >> s & 1]
        if not supports or sum(1 << s for s in supports) != scope:
            raise ValueError("Invalid literal-record support mask")
        if len(supports) == 3 and all(s.bit_count() == 4 for s in supports):
            common = supports[0] & supports[1] & supports[2]
            if common.bit_count() == 3:
                if triangle_tests is None:
                    triangle_tests = list(inequalities(pattern))
                residents = tuple(i for i in range(6) if common >> i & 1)
                results = [ok for r, _, ok in triangle_tests if r == residents]
                if results == [True, True]:
                    continue
        high = [int(x,16) for x in high.split("+")]
        low = [int(x,16) for x in low.split("+")]
        if len(high) != 6 or len(low) != 6 or any(x >= 1 << 64 for x in high+low):
            raise ValueError("Malformed literal masks")
        if any(a & b for a,b in zip(high,low)):
            continue
        if signs is not None:
            result = signs.propagate(high,low)
            if result is None:
                continue
            high,low = result
        if ((order is not None and order.inconsistent(high,low)) or
                (bases and bases.inconsistent(high,low)) or (pivot and pivot.inconsistent(high,low)) or
                (signed and signed.inconsistent(scope,high,low))):
            continue
        if reduce(or_,supports) != 63:
            raise ValueError("Unexcluded cyclic proper face")
        bit = 1 << len(vertices)
        vertices.append(scope)
        for table, masks in ((positive,high),(nonpositive,low)):
            for i, mask in enumerate(masks):
                while mask:
                    entry = mask & -mask
                    key = i,entry
                    table[key] = table.get(key,0) | bit
                    mask ^= entry
    conflicting = [(high,nonpositive[key]) for key,high in positive.items() if key in nonpositive]
    pending = [(1 << len(vertices))-1]
    visited, groups = set(),set()
    while pending:
        active = pending.pop()
        if active in visited:
            continue
        visited.add(active)
        if len(visited) > work_limit:
            raise ValueError("Incomplete literal split")
        best = None
        for high, low in conflicting:
            a,b = active & high, active & low
            if a and b:
                score = min(a.bit_count(),b.bit_count()), (a|b).bit_count()
                if best is None or score > best[0]:
                    best = score,a,b
        if best is None:
            groups.update(cyclic_groups(vertices[i] for i in range(len(vertices)) if active >> i & 1))
        else:
            _,a,b = best
            pending.extend((active & ~a,active & ~b))
    # Setting additional weight variables to zero preserves a verified portfolio.
    return sorted(g for g in groups if not any(g != h and g & h == g for h in groups))


ABSENT = [sum(1 << s for s in range(63) if not (s >> i & 1)) for i in range(6)]


def peel(supports, high):
    """Remove strictly positive terms of any hypothetical nonpositive mixture."""
    while True:
        previous = supports
        for i in range(6):
            missing = supports & ABSENT[i]
            if missing & ~high[i] == 0:
                supports &= ~missing
        if previous == supports:
            return supports


def rooted_groups(pattern, records, comparisons=False):
    """Use signs of a designated realized cycle throughout its possible component."""
    branches = []
    order = GrowthComparisons(pattern) if comparisons else None
    for record in records:
        raw, hi, lo = record.split(":")
        scope = int(raw,16)
        high, low = ([int(x,16) for x in val.split("+")] for val in (hi,lo))
        if (len(high) != 6 or len(low) != 6 or
                any(v < 0 or v >= 1 << 64 for v in high+low)):
            raise ValueError("Invalid growth literal")
        if any(a & b for a,b in zip(high,low)) or (order and order.inconsistent(high,low)):
            continue
        cyclic_groups([scope])
        branches.append((scope,high,low))
    groups = set()
    for seed,high,low in branches:
        connected = seed
        compatible = [scope for scope, h, l in branches
                      if not any(a & b or c & d for a,b,c,d in zip(high,l,low,h))]
        while True:
            enlarged = reduce(or_, (s for s in compatible if s & connected), connected)
            if enlarged == connected:
                break
            connected = enlarged
        group = peel(connected,high)
        if group:
            groups.add(group)
    return sorted(g for g in groups if not any(g != h and g & h == g for h in groups))


def envelope_groups(pattern, records, comparisons=False):
    """Test every potentially feasible boundary support if a proper cycle occurs."""
    full, groups = [], set()
    order = GrowthComparisons(pattern) if comparisons else None
    for record in records:
        parts = record.split(":")
        scope = int(parts[0],16)
        if scope <= 0 or scope & ~((1 << 63)-2):
            raise ValueError("Invalid cyclic-support mask")
        support_union = reduce(or_, (s for s in range(1,63) if scope >> s & 1),0)
        if support_union == 63:
            if len(parts) != 3:
                raise ValueError("Unexpected proper-face envelope")
            full.append(record)
            continue
        if len(parts) != 4:
            raise ValueError("Missing conditional proper-face envelope")
        high, low = ([int(x,16) for x in val.split("+")] for val in parts[1:3])
        if len(high) != 6 or len(low) != 6 or any(v < 0 or v >= 1 << 64 for v in high+low):
            raise ValueError("Invalid conditional growth literal")
        if any(a & b for a,b in zip(high,low)) or (order and order.inconsistent(high,low)):
            continue
        envelope = int(parts[3],16)
        if envelope < 0 or envelope >> 63:
            raise ValueError("Invalid feasible-support envelope")
        remaining = peel(envelope, high)
        if remaining:
            groups.add(remaining)
    groups.update(literal_groups(pattern, full, comparisons=comparisons))
    return sorted(g for g in groups if not any(g != h and g & h == g for h in groups))


def replay(row):
    graph, negative, _, groups = row
    pattern = pattern_from_masks(graph, negative)
    if canonical_masks(pattern.split("/")) != (graph, negative):
        raise ValueError("Expected canonical six-species support and sign masks")
    for group in groups:
        supports = [s for s in range(63) if group >> s & 1]
        if not (portfolio_minors(pattern, supports) or portfolio_repels(pattern, supports)):
            raise ValueError(f"No repulsion certificate for {graph:x}/{negative:x}/{group:x}")


def read_manifest():
    with (HERE / "portfolio-scopes.tsv").open() as stream:
        records = [(int(r["support_hex"],16), int(r["negative_hex"],16), r["scope_mode"],
                    [int(m,16) for m in r["component_masks"].split(",") if m])
                   for r in csv.DictReader(stream, delimiter="\t")]
    keys = [(g,n) for g,n,_,_ in records]
    if not keys or keys != sorted(set(keys)):
        raise ValueError("The scope manifest must contain distinct canonical masks in numeric order")
    literal_modes = {"sign-literals","portfolio-literals","portfolio-closure","portfolio-envelope"}
    polynomial_modes = {"portfolio-literals-"+s for s in ("elimination","minors","anchored")}
    modes = {"sign","portfolio","portfolio-closure-mixtures","portfolio-closure-principal",
             "portfolio-closure-ratecofactors"} | polynomial_modes | literal_modes | {m+"-comparisons" for m in literal_modes}
    if any(mode not in modes or (not groups and mode in {"sign","portfolio"})
           for _,_,mode,groups in records):
        raise ValueError("Invalid scope mode or component list")
    with gzip.open(HERE / "portfolio-scopes.tsv.gz", "rt", encoding="ascii") as stream:
        lookup = [(int(r["support_hex"],16), int(r["negative_hex"],16))
                  for r in csv.DictReader(stream, delimiter="\t")]
    if keys != lookup:
        raise ValueError("Canonical lookup differs from the proof manifest")
    with (HERE / "conditional-minor-identities.jsonl").open(encoding="ascii") as stream:
        identity_keys = [(int(row["support_hex"],16),int(row["negative_hex"],16))
                         for line in stream for row in [json.loads(line)]]
    requested = {(g,n) for g,n,mode,_ in records if mode == "portfolio-closure-ratecofactors"}
    if len(set(identity_keys)) != len(identity_keys) or set(identity_keys) != requested:
        raise ValueError("Conditional determinant identities differ from the scope manifest")
    return records


def reconstruct(job):
    key, mode, comparisons, elimination, minors, anchored, value = job
    if mode == "portfolio-closure-mixtures":
        check_mixtures(pattern_from_masks(*key),value)
        groups = []
    elif mode == "portfolio-closure-ratecofactors":
        pattern = pattern_from_masks(*key)
        check_mixtures(pattern,value,ConditionalCofactors(pattern,key))
        groups = []
    elif mode == "portfolio-closure-principal":
        groups = literal_groups(pattern_from_masks(*key),value.split(","),comparisons=True,
                                elimination=True,minors=True,anchored=True,principal_signs=True)
    elif mode.endswith("-literals") or mode in {"portfolio-closure","portfolio-envelope"}:
        group_function = {"portfolio-closure":rooted_groups,
                          "portfolio-envelope":envelope_groups}.get(mode,literal_groups)
        kwargs = {"comparisons":comparisons}
        if elimination:
            kwargs["elimination"] = True
        if minors:
            kwargs["minors"] = True
        if anchored:
            kwargs["anchored"] = True
        groups = group_function(pattern_from_masks(*key), value.split(","), **kwargs)
    else:
        groups = cyclic_groups(int(v,16) for v in value.split(","))
    return key,groups


def check_scopes(records, command, workers):
    with tempfile.TemporaryDirectory() as tmp:
        filename = Path(tmp) / "input.tsv"
        for mode in sorted({row[2] for row in records}):
            selected = [r for r in records if r[2] == mode]
            filename.write_text("".join(f"{g:x}\t{n:x}\n" for g,n,_,_ in selected), encoding="ascii")
            anchored = mode.endswith("-anchored")
            elimination = mode.endswith("-elimination") or anchored
            minors = mode.endswith("-minors")
            source_mode = mode.removesuffix("-comparisons").removesuffix("-elimination").removesuffix("-minors").removesuffix("-anchored")
            comparisons = source_mode != mode
            scanner_mode = source_mode.removesuffix("-mixtures").removesuffix("-principal").removesuffix("-ratecofactors")
            completed = subprocess.run([*command,scanner_mode,str(filename),str(workers),"120000"],
                                       capture_output=True, text=True, check=True)
            jobs = []
            for r in csv.DictReader(completed.stdout.splitlines(), delimiter="\t"):
                value = r["cycle_support_masks"]
                if not value or value == "LIMIT":
                    raise ValueError("The path enumerator did not reproduce the nonempty cycle list")
                key = int(r["support_hex"],16), int(r["negative_hex"],16)
                jobs.append((key,source_mode,comparisons,elimination,minors,anchored,value))
            with ProcessPoolExecutor(max_workers=workers) as pool:
                found = dict(pool.map(reconstruct,jobs))
            if len(jobs) != len(found):
                raise ValueError("Duplicate path-enumeration row")
            if found != {(g,n):groups for g,n,_,groups in selected}:
                raise ValueError("Recomputed union of possible cyclic supports differs from the manifest")


def check_realized_cycles():
    from check_portfolio_paths import check_controls, literals
    from invasion_query import setup
    from witness_faces import equilibrium
    records = json.loads((HERE / "portfolio-ten.json").read_text())
    check_controls(records)
    with (HERE / "portfolio-ten-controls.tsv").open() as stream:
        parameters = {(r["id"],int(r["path_index"])):r for r in csv.DictReader(stream, delimiter="\t")}
    for row in records:
        ordinary = GrowthElimination(row["pattern"])
        signed = AnchoredElimination(row["pattern"])
        signs = PrincipalSigns(row["pattern"])
        entries, _ = setup(row["pattern"])
        for index,path in enumerate(row["paths"]):
            yes, no = literals(path,63)
            high = [sum(1 << s for s,j in yes if i == j) for i in range(6)]
            low = [sum(1 << s for s,j in no if i == j) for i in range(6)]
            scope = sum(1 << s for s in path)
            if ordinary.inconsistent(high,low) or signed.inconsistent(scope,high,low):
                raise ValueError("Polynomial elimination excluded a rationally realized cycle")
            inferred = signs.propagate(high,low)
            control = parameters[row["id"],index]
            gains = list(map(Fraction,control["gains"].split(",")))
            z = list(map(Fraction,control["interior_equilibrium"].split(",")))
            interaction = [[-sign * (gains[m.bit_length()-1] if m else Fraction(1))
                            for sign,m in coeffs] for coeffs in entries]
            intrinsic = [-sum(a*x for a,x in zip(coeffs,z)) for coeffs in interaction]
            high, low = [0]*6, [0]*6
            for s in range(63):
                resident = [i for i in range(6) if s >> i & 1]
                _, rates = equilibrium(interaction,intrinsic,resident)
                for i in range(6):
                    if i not in resident:
                        (high if rates[i] > 0 else low)[i] |= 1 << s
            if ordinary.inconsistent(high,low) or signed.inconsistent(scope,high,low):
                raise ValueError("Polynomial elimination contradicted an exact full sign table")
            if inferred is None or any(a & d or b & c for a,b,c,d in zip(*inferred,high,low)):
                raise ValueError("Principal sign propagation contradicted a rational cycle")


def check_zero_rates():
    from invasion_query import setup
    from witness_faces import equilibrium
    pattern = json.loads((HERE / "portfolio-ten.json").read_text())[0]["pattern"]
    entries,_ = setup(pattern)
    matrix = [[Fraction(-sign) for sign,_ in row] for row in entries]
    intrinsic = [-sum(row) for row in matrix]
    high,low = [0]*6,[0]*6
    ties = 0
    for s in range(63):
        _,rates = equilibrium(matrix,intrinsic,[i for i in range(6) if s >> i & 1])
        for i,v in enumerate(rates):
            if not s >> i & 1:
                (high if v > 0 else low)[i] |= 1 << s
                ties += v == 0
    signs = PrincipalSigns(pattern)
    if not ties or signs.propagate(high,low) != (high,low):
        raise ValueError("Principal sign propagation contradicted an exact zero-rate realization")


def check_attracting_mixture():
    from witness_faces import determinant, equilibrium
    example = next(row for row in json.loads((HERE / "witnesses-pruned.json").read_text())
                   if row["sample"] == "N1")
    matrix = [list(map(Fraction,row)) for row in example["A"]]
    intrinsic = list(map(Fraction,example["r"]))
    vertices = tuple(example["cycle"])
    pattern = "/".join("".join("+" if a > 0 else "-" if a < 0 else "0" for a in row)
                       for row in matrix)
    rates = {s:equilibrium(matrix,intrinsic,[i for i in range(6) if s >> i & 1])[1]
             for s in range(63)}
    active = [i for i in range(6) if any(not s >> i & 1 for s in vertices)]
    rows = [[rates[s][i] for s in vertices] for i in active]
    denominator = determinant(rows)
    weights = [determinant([r[:k]+[Fraction(-1)]+r[k+1:] for r in rows])/denominator
               for k in range(len(vertices))]
    if not all(w > 0 for w in weights) or any(sum(a*b for a,b in zip(row,weights)) != -1
                                               for row in rows):
        raise ValueError("Invalid exact nonpositive-mixture control")
    high, low = [0]*6,[0]*6
    for s,values in rates.items():
        for i,v in enumerate(values):
            if not s >> i & 1:
                (high if v > 0 else low)[i] |= 1 << s
    if MixtureElimination(pattern).excludes(vertices,(sum(1 << s for s in vertices),high,low)):
        raise ValueError("Mixture elimination excluded an exact negative control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", required=True, nargs="+",
                        help="AnchorScopes executable, optionally preceded by mono")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    records = read_manifest()
    check_realized_cycles()
    check_zero_rates()
    check_attracting_mixture()
    check_scopes(records, args.scope_command, args.workers)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for _ in pool.map(replay, records):
            pass
    print(f"Reproduced all path scopes and exact principal-minor portfolios for {len(records)} classes.")


if __name__ == "__main__":
    main()
