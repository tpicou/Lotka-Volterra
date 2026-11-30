"""Replay whole-pattern permanence from condensed boundary-growth mixtures."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from pathlib import Path
import subprocess
import tempfile

from anchored_graph import canonical_masks
from check_scoped_portfolios import pattern_from_masks, peel
from condensed_cycles import single_gain_repels
from covariance_growth import CovarianceGrowth
from pair_cycle import PairCycle
from portfolio_minors import portfolio_minors
from portfolio_repulsion import portfolio_repels
from principal_signs import PrincipalSigns
from row_dual import parse_scope_field


HERE = Path(__file__).resolve().parent


def with_feasible_supports(high, supports):
    result = list(high)
    for s in supports:
        for i in range(6):
            if s >> i & 1:
                result[i] |= 1 << (s ^ (1 << i))
    return tuple(result)


def repels_pattern(pattern, field):
    if not field or field == "LIMIT":
        raise ValueError("Incomplete closure enumeration")
    signs = PrincipalSigns(pattern)
    pairs = PairCycle(pattern)
    covariance = CovarianceGrowth(pattern)

    @lru_cache(maxsize=256)
    def propagate(high, low):
        return signs.propagate(high, low)

    @lru_cache(maxsize=512)
    def portfolio(vertices):
        return portfolio_minors(pattern, vertices) or portfolio_repels(pattern, vertices)

    records = []
    for scope, high, low in parse_scope_field(field):
        result = propagate(high, low)
        if result is None:
            continue
        vertices = [s for s in range(1, 63) if scope >> s & 1]
        if sum(1 << s for s in vertices) != scope or reduce(or_, vertices, 0) != 63:
            return False
        high, low = map(tuple, result)
        records.append((scope, high, low))

    for scope, high, low in records:
        compatible = [other for other, h, l in records
                      if not any(a & b or c & d for a, b, c, d in zip(high, l, low, h))]
        component = scope
        while True:
            expanded = reduce(or_, (s for s in compatible if s & component), component)
            if expanded == component:
                break
            component = expanded
        remainder = peel(component, high)
        vertices = tuple(s for s in range(1, 63) if remainder >> s & 1)
        if not vertices:
            continue
        # An auxiliary column that receives virtual mass must be feasible. A
        # strictly positive deletion rate certifies the corresponding abundance.
        if (with_feasible_supports(high, vertices) == high
                and single_gain_repels(pairs, vertices, high, low)):
            continue
        if pairs.mixture_repels(vertices, high, low) or portfolio(vertices):
            continue
        for size in range(1, len(vertices)+1):
            for active in combinations(vertices, size):
                mask = sum(1 << s for s in active)
                if peel(mask, high) != mask:
                    continue
                # Positive mass at every active support ensures its feasibility.
                # The sign propagation at this stage uses only that stratum.
                augmented = with_feasible_supports(high, active)
                actual = (high, low) if augmented == high else propagate(augmented, low)
                if actual is None:
                    continue
                h, l = actual
                if (peel(mask, h) != mask or single_gain_repels(pairs, active, h, l)
                        or pairs.mixture_repels(active, h, l) or portfolio(active)
                        or covariance.excludes(active, h, l)):
                    continue
                return False
    return True


def verify(job):
    graph, negative, field = job
    pattern = pattern_from_masks(graph, negative)
    if canonical_masks(pattern.split("/")) != (graph, negative):
        raise ValueError("A canonical signed pattern is required")
    if not repels_pattern(pattern, field):
        raise ValueError(f"An active stratum remains open for {graph:x}/{negative:x}")
    return graph, negative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope-command", required=True, nargs="+")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    with (HERE / "condensed-growth.tsv").open(encoding="ascii") as stream:
        keys = [(int(r["support_hex"], 16), int(r["negative_hex"], 16))
                for r in csv.DictReader(stream, delimiter="\t")]
    if not keys or keys != sorted(set(keys)):
        raise ValueError("Expected distinct canonical keys in numeric order")
    # Keep a known attracting control in the same end-to-end replay.
    with (HERE / "new-obstructions-fast.tsv").open(encoding="ascii") as stream:
        controls = [canonical_masks(r["pattern"].split("/"))
                    for r in csv.DictReader(stream, delimiter="\t") if r["name"] in ("F1", "F2")]
    if len(set(controls)) != 2 or set(controls) & set(keys):
        raise ValueError("Unexpected attracting controls")
    with tempfile.TemporaryDirectory() as tmp:
        inputs = Path(tmp) / "keys.tsv"
        inputs.write_text("".join(f"{a:x}\t{b:x}\n" for a,b in [*keys, *controls]), encoding="ascii")
        output = subprocess.check_output(
            [*args.scope_command, "portfolio-closure", str(inputs), str(args.workers), "120000"],
            text=True)
    rows = [(int(r["support_hex"], 16), int(r["negative_hex"], 16), r["cycle_support_masks"])
            for r in csv.DictReader(output.splitlines(), delimiter="\t")]
    if [(g, n) for g, n, _ in rows] != [*keys, *controls]:
        raise ValueError("Closure scanner returned unexpected keys or ordering")
    for g, n, field in rows[len(keys):]:
        if repels_pattern(pattern_from_masks(g, n), field):
            raise ValueError("A known attracting control was classified as permanent")
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        verified = list(pool.map(verify, rows[:len(keys)]))
    print(f"Verified {len(verified)} whole-pattern permanence certificates and two attracting controls.")


if __name__ == "__main__":
    main()
