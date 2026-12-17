"""Use lake env python scripts/check_elimination.py N in a fresh build of paper N."""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from check_kernel import checked_modules
from check_sources import FORBIDDEN, reachable_sources, scrub

PAPERS = {
    5: ("SurvivingWeights", "surviving-weights", "ReadFive", 71, 14),
    4: ("RelayReduction", "species-elimination", "ReadFour", 63, 11),
}


def closure(root):
    sources = {}

    def visit(name):
        if name in sources:
            return
        path = Path(*name.split(".")).with_suffix(".lean")
        body = scrub(path.read_text("utf8"))
        if FORBIDDEN.search(body):
            raise ValueError(f"Unexpected proof shortcut in {path}")
        sources[name] = body
        for dep in re.findall(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+(Maths\.[\w.]+)", body):
            visit(dep)

    visit(root)
    return reachable_sources(sources, (root,))


def check_reader(text, count):
    matches = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.M)
    if len(matches) != count or len({n for n, _ in matches}) != count:
        raise ValueError("Missing or duplicated reader reports")
    for name, deps in matches:
        if not {s.strip() for s in deps.split(",")} <= {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected axiom in {name}")


def check(paper, logdir=None):
    group, slug, reader, count, statements = PAPERS[paper]
    root = "Maths.LotkaVolterra" + group
    modules = closure(root)
    if len(modules) != count or closure(root + ".Audit") != modules - {root}:
        raise ValueError("Check the audit scope and module count")
    folder = Path("research") / ("lotka-volterra-" + slug)
    source = folder / (reader + ".lean")
    if FORBIDDEN.search(scrub(source.read_text("utf8"))):
        raise ValueError("Unexpected proof shortcut in reader")
    if logdir:
        kernel = (logdir / "kernel.txt").read_text("utf8")
        report = (logdir / "statements.txt").read_text("utf8")
        reader_log = (logdir / "reader.txt").read_text("utf8")
    else:
        env = dict(os.environ, LEAN_NUM_THREADS="1")

        def run(*cmd, extra=None):
            local = env.copy()
            if extra:
                local["LEAN_PATH"] = str(extra) + os.pathsep + local["LEAN_PATH"]
            output = subprocess.check_output(cmd, env=local, encoding="utf8")
            print(output, end="", flush=True)
            return output

        with tempfile.TemporaryDirectory() as tmp:
            obj = Path(tmp).resolve() / (reader + ".olean")
            report = run("lean", "-DautoImplicit=false", "-DwarningAsError=true", f"--root={folder}", "-o", str(obj), str(source))
            reader_log = run("leanchecker", "-v", reader, extra=obj.parent)
        kernel = run("leanchecker", "-v", "Maths")
    for output in (kernel, report, reader_log):
        if re.search(r"(?:^|: )warning:", output, re.M):
            raise ValueError("Unexpected warning in the reader or kernel replay")
    check_reader(report, statements)
    checked_modules({reader}, reader_log)
    checked_modules(modules, kernel)
    print(f"Paper {paper} passed for {len(modules)} modules and {statements} reader reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", type=int, choices=PAPERS)
    parser.add_argument("--logs", type=Path, help="Check recorded coverage without invoking Lean")
    args = parser.parse_args()
    check(args.paper, args.logs)
