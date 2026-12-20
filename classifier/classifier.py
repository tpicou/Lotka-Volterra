"""Run the six-species Lean decision or verify its proofs against a completed build."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent / "verification"))
from replay import Replay, digest, encode, freeze, identity, invoke, require, sha, validate_log

FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
DECISION = "Maths.SixSpeciesClassification.GraphDecision"


def load(path):
    return json.loads(path.read_bytes())


def execute(out, bins, packages, args):
    """Use the graph import only. An existing trusted build is required."""
    run = load(out / "identity.json")
    lean = bins / ("lean.exe" if os.name == "nt" else "lean")
    require(sha(lean) == run["tools"][lean.name] and run["options"] == FLAGS, "Different Lean tool or options")
    graph = load(out / "graph.json")
    require(digest(encode(graph)) == run["graph"], "Graph changed")
    key = digest(encode(run))
    checked = {}

    def visit(module):
        if module not in checked:
            row = load(out / "records" / (module + ".json"))
            node = graph[module]
            require(row["run"] == key and row["name"] == module and row["warnings"] == 0 and
                    row["src"] == node["src"] and row["inputs"] == node["inputs"] and
                    row["imports"] == {k: visit(k) for k in node["imports"]}, "Receipt mismatch: " + module)
            path = out / "objects" / Path(*module.split(".")).with_suffix(".olean")
            require(sha(path) == row["object"], "Object mismatch: " + module)
            checked[module] = row["object"]
        return checked[module]

    visit(DECISION)
    libs = [packages / name / ".lake/build/lib/lean" for name in run["packages"]]
    require(all(p.is_dir() for p in libs), "Missing package cache")
    path = os.pathsep.join(map(str, [out / "objects", *libs]))
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=path)
    return subprocess.call([lean, *FLAGS, "--run", "DecisionCli.lean", *args], cwd=HERE, env=env)


def readers(tools, reports, env, project, exhaustive):
    from cases import fixtures, compare

    def call(cmd, log):
        path = reports / log
        with path.open("xb") as stream:
            invoke(cmd, reports, env, stream)
        text = path.read_text("utf8")
        require(not re.search(r"warning:|error:|PANIC|sorryAx|uncaught exception", text), log)
        return text

    def compile_one(module):
        source = module + ".lean"
        shutil.copyfile(HERE / source, reports / source)
        log = call([tools[0], *FLAGS, "-o", module + ".olean", source], module + ".compile.log")
        kernel = call([tools[1], "-v", module], module + ".kernel.log")
        validate_log(module, kernel)
        print("PASS", module, sha(reports / source), flush=True)
        return log

    compile_one("DecisionCli")
    audit = compile_one("Audit")
    rows = re.findall(r"^AUDIT (.+): \[([^\]]*)\]$", audit, re.M)
    require(rows and len(dict(rows)) == len(rows) and audit.splitlines()[-1] == f"CHECKED {len(rows)} declarations",
            "Incomplete CLI audit")
    require({"main", "LVDecision.classify", "LVDecision.parse_iff", "LVDecision.signs",
             "LVDecision.result_iff", "LVDecision.malformed_iff", "LVDecision.graph_correct",
             "LVDecision.relabel_accepts"} <= dict(rows).keys(), "Missing CLI declarations")
    full = compile_one("Final")
    expected = [f"AUDIT LVDecision.{name}: [propext, Classical.choice, Quot.sound]"
                for name in ("accepts_iff", "positive_iff", "negative_iff")]
    require(full.splitlines() == expected, "Unexpected classification axiom report")
    cases, expected = fixtures(project, exhaustive)
    (reports / "cases.txt").write_bytes(("\n".join(cases) + "\n").encode("utf8"))
    shutil.copyfile(HERE / "Batch.lean", reports / "Batch.lean")
    actual = call([tools[0], *FLAGS, "Batch.lean"], "Batch.log")
    compare(cases, expected, actual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain-bin", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="Completed classification build")
    parser.add_argument("--project", type=Path, default=HERE.parent, help="Clean source checkout for --verify")
    parser.add_argument("--verify", type=Path, metavar="REPORTS", help="Verify proofs into a fresh directory")
    parser.add_argument("--exhaustive", action="store_true", help="Include all edge subsets and relabelings")
    parser.add_argument("args", nargs="*", help="Supply a single sign matrix after --")
    args = parser.parse_args()
    out, bins, packages = args.out.resolve(), args.toolchain_bin.resolve(), args.packages.resolve()
    if args.verify is None:
        if args.exhaustive:
            parser.error("--exhaustive requires --verify")
        return execute(out, bins, packages, args.args)
    if args.args:
        parser.error("omit matrix arguments when verifying")
    project, reports = args.project.resolve(), args.verify.resolve()
    require(not any(reports.is_relative_to(d) for d in [out, project, bins, packages, HERE]),
            "Choose a separate reports directory")
    revision = load(out / "identity.json")["baseline"]
    run, tools, libs = identity(project, bins, packages, revision)
    graph = freeze(project)
    require(run["options"] == FLAGS and (out / "identity.json").read_bytes() == encode(run)
            and (out / "graph.json").read_bytes() == encode(graph), "Wrong build")
    replay = Replay(project, out, graph, tools, libs, run)
    lock = out / "active"
    lock.mkdir()
    try:
        reports.mkdir(parents=True)
        records = replay.verify(True)
        print("VERIFIED", len(records), "modules", digest(encode(records)), flush=True)
        env = dict(replay.env, LEAN_PATH=str(reports) + os.pathsep + replay.env["LEAN_PATH"])
        readers(tools, reports, env, project, args.exhaustive)
        require(identity(project, bins, packages, revision)[0] == run, "Inputs changed during verification")
        print("PASS classifier verification", revision)
    finally:
        lock.rmdir()
    return 0


if __name__ == "__main__":
    sys.exit(main())
