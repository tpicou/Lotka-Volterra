"""Exhaust the one-fast-species Schur reductions approaching the four five-species seeds."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path

from classify import MOTIFS, RELAYS, parse

SEEDS = tuple(m.split("/") for m in MOTIFS)
ORDERS = tuple(permutations(range(6)))


def positive_cycle(bounds):
    """An edge (u,v,strict) requires v = O(u), or v = o(u) in the strict case."""
    reach = [1 << i for i in range(10)]
    for left, right, _ in bounds:
        reach[left] |= 1 << right
    for k in range(10):
        for i in range(10):
            if reach[i] >> k & 1:
                reach[i] |= reach[k]
    return any(strict and reach[right] >> left & 1 for left, right, strict in bounds)


def test_reduction(host, order, seed):
    """Necessary bounds when the sign matrix of H + b c^T tends to the named seed."""
    slow, pivot = order[:5], order[5]
    bounds = []
    for i, row in enumerate(slow):
        for j, col in enumerate(slow):
            target, direct = seed[i][j], host[row][col]
            output, input_sign = host[row][pivot], host[pivot][col]
            via = "0" if "0" in (output, input_sign) else "+" if output == input_sign else "-"
            if target != "0" and target != direct and target != via:
                return "sign"
            if via == "0":
                continue
            # Vertices i and 5+j correspond to |b_i| and 1/|c_j|, respectively.
            if target == "0":
                if direct == "0" or direct == via:
                    bounds.append((5+j, i, True))
            else:
                if direct != target:
                    bounds.append((i, 5+j, False))
                if direct == "0" or direct == via:
                    bounds.append((5+j, i, False))
    return "vanishing product" if positive_cycle(bounds) else "possible"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximal", type=Path, required=True,
                        help="output of frontier STRONG.tsv 6 --relay-baseline")
    args = parser.parse_args()
    templates = args.maximal.read_text(encoding="utf-8-sig").splitlines()
    if len(templates) != 617 or len(set(templates)) != 617:
        raise ValueError("Expected all 617 distinct maximal strong hosts avoiding the relay family")
    encoded = ("\n".join(sorted(templates))+"\n").encode("ascii")
    if sha256(encoded).hexdigest() != "e3984278d6b648f54022905a8f9c843126a0fb86d090396c9dac11a0027af412":
        raise ValueError("Maximal hosts differ from the independently generated relay baseline")
    counts = Counter()
    for pattern in templates:
        host = parse(pattern)
        for order in ORDERS:
            for seed in SEEDS:
                reason = test_reduction(host, order, seed)
                if reason == "possible":
                    raise ValueError(f"Unexcluded limiting reduction: {pattern}, {order}, {seed}")
                counts[reason] += 1
    # Every actual star construction must survive this necessary test.
    controls = list(RELAYS.values())
    controls.extend("/".join([*(row+"0" for row in seed), "00000-"]) for seed in SEEDS)
    for pattern in controls:
        host = parse(pattern)
        if not any(test_reduction(host, order, seed) == "possible" for order in ORDERS for seed in SEEDS):
            raise ValueError(f"Rejected an explicit relay or uncoupled motif: {pattern}")
    print(f"Verified {len(templates)} maximal hosts and {sum(counts.values()):,} choices of seed "
          f"and ordered vertices. Signs exclude {counts['sign']:,}. A vanishing product around "
          f"a cycle excludes {counts['vanishing product']:,}. All {len(controls)} controls passed.")


if __name__ == "__main__":
    main()
