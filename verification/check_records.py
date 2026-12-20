"""Check the saved warning-free evidence offline. This does not run the Lean kernel."""
import csv
import gzip
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import readers
import replay as r
from replay import require, sha, digest, encode

ROOT = Path(__file__).resolve().parents[1]
SAVED = ROOT / "verification/verified"
PROOF = "e96d54a685e62f3bbcd4cf03a542768bf6458aaa"
RECEIPTS = "25dd7dad149ca959a4d0d99c6bcdd9f02e0afabfdcde353ac1a6e24eacdd0989"


def text(path):
    return path.read_text("utf8")


def table(path, count):
    with path.open(encoding="utf8", newline="") as file:
        rows = list(csv.DictReader(file, delimiter="\t"))
    by_name = {row["module"]: row for row in rows}
    require(len(rows) == len(by_name) == count, f"Wrong module set in {path}")
    for name, row in by_name.items():
        require(row["warnings"] == "0" and sha(ROOT / r.rel(name)) == row["source_sha256"], name)
    return by_name


def coverage(names, log):
    require(not re.search(r"warning:|error:|PANIC|sorryAx", log), "Unexpected diagnostic")
    require(sorted(names) == sorted(re.findall(r"^replaying (\S+)$", log, re.M)),
            "Wrong kernel coverage")


def classification():
    folder = SAVED / "classification"
    graph = json.loads((folder / "graph.json").read_bytes())
    run = json.loads((folder / "identity.json").read_bytes())
    require(digest(encode(graph)) == r.GRAPH == run["graph"] and run["baseline"] == PROOF and
            run["harness"] == sha(Path(r.__file__)) and run["pins"] == r.PINS and
            run["options"] == ["-DautoImplicit=false", "-DwarningAsError=true"], "Wrong build")
    for path, pin in r.PINS.items():
        require(sha(ROOT / path) == pin, path)
    key = digest(encode(run))
    rows = table(folder / "build.tsv", 2890)
    require(rows.keys() == graph.keys() and len(r.order_graph(graph)[r.TARGET]) == 2889,
            "Classification closure mismatch")
    records = {}
    for name, row in rows.items():
        node = graph[name]
        require(node["src"] == row["source_sha256"], name)
        records[name] = dict(run=key, name=name, src=node["src"], inputs=node["inputs"],
                             imports={k: rows[k]["object_sha256"] for k in node["imports"]},
                             object=row["object_sha256"], bytes=int(row["bytes"]),
                             log=row["log_sha256"], warnings=0)
    require(digest(encode(records)) == RECEIPTS, "Classification receipt digest mismatch")
    r.validate_log(r.TARGET, text(folder / "final-assembly.txt"))
    for module, count, proofs in (("Dynamics", 29, 1), ("Chain", 12, 2)):
        evidence = SAVED / "comparison" / module
        comparison = json.loads((evidence / "passed.json").read_bytes())
        record = records["Maths.SixSpeciesClassification.Hybrid." + module]
        require(comparison["module"] == record["name"] and comparison["object"] == record["object"]
                and comparison["repaired_source"] == record["src"] and comparison["kernel_replay"]
                and comparison["declarations"] == count and len(comparison["proven"]) == proofs, module)
        old, new = (text(evidence / (part + ".txt")) for part in ("original", "repaired"))
        def dependencies(output):
            entries = re.findall(r"^AXIOMS (.+?) \[([^\]]*)\]$", output, re.M)
            require(len(entries) == len(dict(entries)) == count and
                    f"CHECKED {count} declarations" in output, module)
            return {name: sorted(axes.split()) for name, axes in entries}
        require(dependencies(old) == dependencies(new) and
                f"PROVED {proofs} original statements" in new and
                all(f"RESTORED {n} [" in new for n in comparison["proven"]), module)
        r.validate_log("CheckOriginal", text(evidence / "kernel.txt"))
    with tempfile.TemporaryDirectory() as temp:
        reference = Path(temp) / "original.txt"
        reference.write_bytes(gzip.decompress((folder / "reference.txt.gz").read_bytes()))
        readers.verify_reference(reference)
    report = gzip.decompress((folder / "audit.txt.gz").read_bytes())
    readers.audit(report.decode("utf8").replace("\r\n", "\n"))
    passes = []
    for reader in ("CheckRelease", "InspectClassification", "CheckCover"):
        path = folder / (reader + ".txt")
        require(text(path).split() == text(ROOT / "verification/expected" / path.name).split(), reader)
        passes.append(f"PASS {reader} {sha(path)}")
    passes.append("PASS AuditClassification " + digest(report))
    require(text(folder / "readers.txt").splitlines() == passes, "Reader results differ")
    print("Paper 2 passed. 2,890 receipts, four readers and 480,186 theorem axiom lists.")


def classifier():
    folder = ROOT / "classifier"
    evidence = folder / "evidence"
    data = json.loads((evidence / "results.json").read_bytes())
    require(data["proof_commit"] == PROOF and data["graph_sha256"] == r.GRAPH and
            data["input_archive_manifest_sha256"] == sha(ROOT / "verification/archives.tsv"),
            "Classifier baseline changed")
    for path, pin in data["file_sha256"].items():
        require(sha(folder / path) == pin, path)
    for module in ("DecisionCli", "Audit", "Final"):
        r.validate_log(module, text(evidence / (module + ".kernel.log")))
    expected = [f"AUDIT LVDecision.{name}: [propext, Classical.choice, Quot.sound]"
                for name in ("accepts_iff", "positive_iff", "negative_iff")]
    require(text(evidence / "Final.compile.log").splitlines() == expected, "Classifier axioms")
    audit = text(evidence / "Audit.compile.log").splitlines()
    require(audit[-1] == "CHECKED 48 declarations" and len(audit) == 49, "Classifier audit")
    names = set()
    for line in audit[:-1]:
        m = re.fullmatch(r"AUDIT (.+): \[([^\]]*)\]", line)
        require(m and m[1] not in names, line)
        names.add(m[1])
        axes = m[2].split(", ") if m[2] else []
        require(len(set(axes)) == len(axes) and
                set(axes) <= {"propext", "Classical.choice", "Quot.sound"}, line)
    cases = json.loads((evidence / "regression.json").read_bytes())
    require(len(cases) == len(dict(cases)) == data["cases"] == 140, "Regression coverage")
    print("Classifier records passed. 48 CLI declarations, three verdict theorems and 140 cases.")


def other_targets():
    folder = SAVED / "default"
    rows = table(folder / "build.tsv", 756)
    coverage(rows, text(folder / "kernel.txt"))
    report = gzip.decompress((folder / "audit.txt.gz").read_bytes()).decode("utf8")
    lines = re.sub(r"\n +", " ", report).splitlines()
    require(lines[-1] == "AUDIT PASSED: 60707 declarations, including 51633 theorem declarations; "
            "standard axioms only.", "Wrong default totals")
    names = set()
    for line in lines[:-1]:
        m = re.fullmatch(r"AUDIT (.+): \[([^\]]*)\]", line)
        require(m and m[1] not in names, line)
        names.add(m[1])
        axes = m[2].split(", ") if m[2] else []
        require(len(set(axes)) == len(axes) and
                set(axes) <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(len(names) == 51633, "Incomplete default theorem audit")
    first = SAVED / "paper-1"
    coverage(table(first / "sources.tsv", 20), text(first / "kernel.txt"))
    witness = re.findall(r"^'Maths\.Counterexample\.(\w+)' depends on axioms: \[([^\]]*)\]$",
                         text(first / "axioms.txt"), re.M)
    require(len(witness) == 4 and set(dict(witness)) ==
            {"witness_boundary_attracts", "witness_cycle_attracts", "six_species_counterexample",
             "open_basin_with_species_approaching_zero"} and
            all(sorted(re.split(r",\s*", axes)) == ["Classical.choice", "Quot.sound", "propext"]
                for _, axes in witness), "Wrong witness axioms")
    third = SAVED / "paper-3"
    sources = json.loads((third / "sources.json").read_bytes())
    require(len(sources) == 63 and all(sha(ROOT / p) == h for p, h in sources.items()),
            "Paper 3 source mismatch")
    log = text(third / "build-and-replay.txt")
    modules = [p[:-5].replace("/", ".") for p in sources]
    # Parallel compiler status writes can share a line. Split at the exact
    # repeated marker and require every module name exactly once.
    messages = re.sub(r"(?<=\w)Compiling Maths\.", "\nCompiling Maths.", log)
    require(sorted(re.findall(r"^Compiling (.*)$", messages, re.M)) == sorted(modules),
            "Paper 3 compiler coverage mismatch")
    # verify_lean.py invokes leanchecker once per name. Lean 4.34.1 also
    # replays the 52 descendants when it checks the import root by prefix.
    coverage([name for prefix in modules for name in modules
              if name == prefix or name.startswith(prefix + ".")], log)
    require("AUDIT PASSED: 61 modules, 1002 declarations, 772 theorem declarations." in log,
            "Missing Paper 3 audit")
    print("Default build and Papers 1 and 3 passed. 756, 20 and 63 kernel records.")
    package = ROOT / "research/lotka-volterra-elimination"
    for directory in (ROOT, package):
        subprocess.run([sys.executable, "-B", "verification/elimination/check.py"],
                       cwd=directory, check=True)
    for path in (package / "Maths").rglob("*.lean"):
        require(path.read_bytes() == (ROOT / path.relative_to(package)).read_bytes(), str(path))
    for name in ("species-elimination", "surviving-weights"):
        for suffix in ("typ", "pdf"):
            path = Path("research/lotka-volterra-" + name) / ("paper." + suffix)
            require(sha(package / path) == sha(ROOT / path), str(path))
    print("Papers 4 and 5 passed in both layouts. Manuscripts and Lean sources agree.")


if __name__ == "__main__":
    require(sys.version_info >= (3, 12), "Use Python 3.12 or later")
    for line in text(SAVED / "SHA256SUMS").splitlines():
        pin, path = line.split("  ", 1)
        require(sha(SAVED / path) == pin, path)
    classification()
    other_targets()
    classifier()
