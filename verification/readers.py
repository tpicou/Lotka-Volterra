"""Recheck receipts, then compile and kernel-replay the four release readers."""
import argparse
import os
from pathlib import Path
import re
import shutil

from replay import Replay, encode, freeze, identity, invoke, require, sha

ROOT = Path(__file__).resolve().parent


def audit(text):
    # Lean wraps axiom arrays for long declaration names.
    lines = re.sub(r"\n +", " ", text).splitlines()
    require(lines[-2:] == [
        "AUDIT PASSED: 537349 declarations, including 480187 theorem declarations; standard axioms only.",
        "replaying AuditClassification"], "Wrong audit totals or replay")
    names = set()
    for line in lines[:-2]:
        m = re.fullmatch(r"AUDIT (.+): \[([^\]]*)\]", line)
        require(m and m[1] not in names, f"Unexpected audit entry: {line}")
        names.add(m[1])
        axioms = m[2].split(", ") if m[2] else []
        require(len(set(axioms)) == len(axioms) and
                set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(len(names) == 480187, "Incomplete theorem audit")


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
