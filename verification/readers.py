"""Recheck receipts, then compile and kernel-replay the four release readers."""
import argparse
import os
from pathlib import Path
import re
import shutil

from replay import Replay, digest, encode, freeze, identity, invoke, require, sha

ROOT = Path(__file__).resolve().parent
RELEASE_LOG = "c71957695eb51e6f45da69134b28e09c937dce1a66805187fa327c6fef36dd69"
RELEASE_TOTALS = (537349, 480187)
# One unused generated theorem disappeared. See verify_reference for the exact mapping.
TOTALS = (537348, 480186)
INVENTORY = "b58525c2b0f7d4bedd1a1814991832412c40e7ac2e979401610a64ede846b7d1"


def theorem_rows(text, totals):
    # Lean wraps axiom arrays for long declaration names.
    lines = re.sub(r"\n +", " ", text).splitlines()
    declarations, theorems = totals
    require(lines[-2:] == [
        f"AUDIT PASSED: {declarations} declarations, including {theorems} theorem declarations; standard axioms only.",
        "replaying AuditClassification"], "Wrong audit totals or replay")
    rows = {}
    for line in lines[:-2]:
        m = re.fullmatch(r"AUDIT (.+): \[([^\]]*)\]", line)
        require(m and m[1] not in rows, f"Unexpected audit entry: {line}")
        axioms = m[2].split(", ") if m[2] else []
        require(len(set(axioms)) == len(axioms) and
                set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, line)
        rows[m[1]] = sorted(axioms)
    require(len(rows) == theorems, "Incomplete theorem audit")
    return rows


def verify_reference(path):
    """Reproduce the inventory pin solely from the original release report."""
    raw = path.read_bytes()
    require(digest(raw) == RELEASE_LOG, "Wrong release audit")
    rows = theorem_rows(raw.decode("utf8").replace("\r\n", "\n"), RELEASE_TOTALS)
    parent = "Maths.SixSpeciesClassification.PerturbedBox.rate_eq"
    unused, retained = parent + "._simp_1_4", parent + "._simp_1_5"
    require(rows.get(parent) == ["Classical.choice", "Quot.sound", "propext"] and
            rows.get(unused) == [] and rows.get(retained) == ["Quot.sound", "propext"],
            "Unexpected release simp helpers")
    # The retained reverse Finset.mul_sum rule took the unused reverse mul_assoc slot.
    rows[unused] = rows.pop(retained)
    require(TOTALS == (RELEASE_TOTALS[0] - 1, len(rows)) and digest(encode(rows)) == INVENTORY,
            "Inventory pin disagrees with the release")


def audit(text):
    # Check the candidate as emitted. No entries are dropped, renamed or exempted.
    rows = theorem_rows(text, TOTALS)
    require(digest(encode(rows)) == INVENTORY, "Unexpected theorem names or axiom dependencies")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain-bin", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    parser.add_argument("--out", type=Path, required=True, help="Completed build directory")
    parser.add_argument("--reports", type=Path, required=True, help="New directory outside the checkout")
    args = parser.parse_args()
    project, out, reports = ROOT.parent, args.out.resolve(), args.reports.resolve()
    bins, packages = args.toolchain_bin.resolve(), args.packages.resolve()
    require(not any(reports.is_relative_to(d) for d in (project, bins, out, packages)), "Use separate reports")
    run, tools, paths = identity(project, bins, packages, args.revision)
    graph = freeze(project)
    require((out / "identity.json").read_bytes() == encode(run) and
            (out / "graph.json").read_bytes() == encode(graph), "Wrong build")
    replay = Replay(project, out, graph, tools, paths, run)
    reports.mkdir(parents=True)
    lock = out / "active"
    lock.mkdir()
    try:
        replay.verify(True)
        env = dict(replay.env, LEAN_PATH=str(reports) + os.pathsep + replay.env["LEAN_PATH"])
        for name in ("CheckRelease", "InspectClassification", "CheckCover", "AuditClassification"):
            source = name + ".lean"
            shutil.copyfile(ROOT / source, reports / source)
            log = reports / (name + ".txt")
            with log.open("wb") as stream:
                invoke([tools[0], "-DautoImplicit=false", "-DwarningAsError=true", "-o", name + ".olean", source], reports, env, stream)
                invoke([tools[1], "-v", name], reports, env, stream)
            text = log.read_text("utf8")
            require("warning:" not in text, f"Unexpected warning: {name}")
            if name == "AuditClassification":
                audit(text)
            else:
                expected = (ROOT / "expected" / log.name).read_text("utf8")
                require(text.split() == expected.split(), f"Wrong reader output: {name}")
            print("PASS", name, sha(log), flush=True)
        require(identity(project, bins, packages, args.revision)[0] == run, "Inputs changed during audit")
    finally:
        lock.rmdir()


if __name__ == "__main__":
    main()
