"""Reproduce the two-missing-species ring count on the fixed 74-pattern frontier."""
import argparse
import csv
import hashlib
from fractions import Fraction
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from pair_cycle import PairCycle, scan
from condensed_cycles import scan_simple
from check_scoped_portfolios import pattern_from_masks


BASE = "b45c56056364e00ab418fb8416e9aa7eeff9a7c7"
HERE = Path(__file__).resolve().parent


def replay(command, workers):
    # The two-mask projection of the historical frontier is kept locally so a
    # shallow checkout can replay exactly the same experiment. Normalize CRLF.
    source = HERE / "pair-cycle-frontier.tsv"
    normalized = source.read_text(encoding="ascii").encode("ascii")
    if hashlib.sha256(normalized).hexdigest() != "ec2a5a02c4df4ac2b45529cdb9d7de2185b5ce301921014b7eec6a3bea9bb490":
        raise ValueError(f"Historical input differs from the frontier at {BASE}")
    with source.open() as stream:
        keys = [(r["support_hex"], r["negative_hex"]) for r in csv.DictReader(stream, delimiter="\t")]
    if len(set(keys)) != 74 or len(keys) != 74:
        raise ValueError("The historical frontier must contain 74 distinct keys")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        frontier_file = tmp / "frontier.tsv"
        with frontier_file.open("w", encoding="ascii") as stream:
            print("support_hex", "negative_hex", "pattern", sep="\t", file=stream)
            for g, n in keys:
                print(g, n, pattern_from_masks(int(g,16), int(n,16)), sep="\t", file=stream)
        inputs = source
        scopes = tmp / "closures.tsv"
        with scopes.open("wb") as stream:
            subprocess.run([*command, "portfolio-closure", str(inputs), str(workers), "120000"],
                           check=True, stdout=stream)
        result = scan(frontier_file, scopes)
        expected = Counter({(3, True): 11, (4, True): 27, (5, True): 2})
        if result != expected:
            raise ValueError(f"Historical ring replay differs: {result}")
        methods, sizes = Counter(), Counter()
        with scopes.open() as stream:
            for row in csv.DictReader(stream, delimiter="\t"):
                graph, negative = (int(row[key], 16) for key in ("support_hex", "negative_hex"))
                counts = scan_simple(pattern_from_masks(graph, negative), row["cycle_support_masks"])
                for (size, method), count in counts.items():
                    methods[method] += count
                    sizes[size] += count
        if methods != Counter(condensed=141, principal=8, growth=1, anchor=7):
            raise ValueError(f"Historical single-expanding certificates differ: {methods}")
        if sizes != Counter({3: 11, 4: 49, 5: 65, 6: 32}):
            raise ValueError(f"Historical single-expanding lengths differ: {sizes}")
        print(f"All {sum(sizes.values())} single-expanding itineraries excluded or repelling.")
    # C=[[1,1/2],[0,1]] has u=v=1. A zero loss is admissible. At
    # loss=1/4 the local upper bound is attained exactly.
    for loss in (Fraction(0), Fraction(1, 4)):
        b = Fraction(1, 2)
        x, y = b-loss, 1
        gap = b*b*y-4*loss*x
        if gap != (b-2*loss)**2 or (loss == 0 and gap <= 0) or (loss and gap != 0):
            raise ValueError("Two-species zero-loss or sharpness control failed")
    with (HERE / "new-obstructions-fast.tsv").open() as stream:
        patterns = {r["name"]: r["pattern"] for r in csv.DictReader(stream, delimiter="\t")}
    for name in ("F1", "F2"):
        solver = PairCycle(patterns[name])
        ring = (0, 1, 2, 3)
        from condensed_cycles import condensed_repels
        cols = [(ring[(k+1) % 4], 1 << i, 63 ^ (1 << i) ^ (1 << ring[(k+1) % 4]))
                for k, i in enumerate(ring)]
        if solver.repels(ring) or condensed_repels(solver, cols):
            raise ValueError(f"The ring criterion certified the attracting {name} control")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("command", nargs="+", help="AnchorScopes binary, optionally preceded by mono")
    args = parser.parse_args()
    replay(args.command, args.workers)
