"""Offline compiler and per-module kernel replay for the frozen classification proof."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import ctypes
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TARGET = "Maths.SixSpeciesClassification.Hybrid.FinalAssembly"
GRAPH = "6fe5111429f5a5c755aeb6cca43359ac629fd646febd304e103bd24b74956dca"
PINS = {
    "lakefile.lean": "367eb35cec70e0051a68118987a4f21d581d464f8801fbdb7df26c79a705a017",
    "lake-manifest.json": "6869b54bc7f87097d04419982399d0f643eae401e64b2092cbd1f66340bdaf45",
    "lean-toolchain": "8152090414016dd5dc871752f8ce4ecdbd604d9845758e9b9047cb80101280b5",
    "scripts/check_sources.py": "eb4a2283c4bb0ae908872b9f27299540e0ff02f4a2d7bba1dae0104799c019d9",
}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\n]+)", re.M)
INCLUDE = re.compile(r'\binclude_str\s+"([^"]+)"')
GIB = 2**30


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def rel(name, suffix=".lean"):
    require(re.fullmatch(r"Maths(?:\.[A-Za-z0-9_]+)*", name), f"Invalid module {name}")
    return Path(*name.split(".")).with_suffix(suffix)


def inside(project, path):
    resolved = path.resolve(strict=True)
    require(resolved.is_relative_to(project) and resolved.is_file(), f"Invalid input {path}")
    return resolved


def check_source(project, name, row):
    path = project / rel(name)
    require(sha(inside(project, path)) == row["src"], f"Source changed: {name}")
    for item, pin in row["inputs"].items():
        require(sha(inside(project, path.parent / item)) == pin, f"Input changed: {item}")


def freeze(project):
    for item, pin in PINS.items():
        require(sha(inside(project, project / item)) == pin, f"Wrong baseline file: {item}")
    # Use the pinned baseline's nested-comment and string lexer, without executing main.
    lexer = (project / "scripts/check_sources.py").read_bytes()
    require(digest(lexer) == PINS["scripts/check_sources.py"], "Source guard changed")
    guard = {"__name__": "source_guard"}
    exec(compile(lexer, "check_sources.py", "exec"), guard)
    graph, pending = {}, [TARGET]
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        path = project / rel(name)
        raw = inside(project, path).read_bytes()
        text = raw.decode("utf-8-sig")
        stripped = guard["scrub"](text)
        require(not guard["FORBIDDEN"].search(stripped), f"Forbidden declaration: {name}")
        imports = [m for line in IMPORT.findall(stripped) for m in line.split()
                   if m == "Maths" or m.startswith("Maths.")]
        includes = INCLUDE.findall(text)
        require(len(includes) == stripped.count("include_str"), f"Unsupported include: {name}")
        inputs = {k: sha(inside(project, path.parent / k)) for k in includes}
        graph[name] = dict(src=digest(raw), imports=imports, inputs=inputs)
        pending.extend(imports)
    require(len(graph) == 2890 and digest(encode(graph)) == GRAPH, "Wrong proof graph or inputs")
    return graph


def order_graph(graph):
    topo = graphlib.TopologicalSorter({k: graph[k]["imports"] for k in sorted(graph)})
    closure = {}
    for name in topo.static_order():
        closure[name] = set().union(*(closure[m] | {m} for m in graph[name]["imports"]))
    return closure


def git(path, *args):
    return subprocess.check_output(["git", *args], cwd=path, text=True).strip()


def identity(project, bins, packages, revision):
    for name, pin in PINS.items():
        require(sha(inside(project, project / name)) == pin, f"Baseline file changed: {name}")
    require(git(project, "rev-parse", "HEAD") == revision, "Wrong release revision")
    require(not git(project, "diff", "HEAD", "--name-only"), "Tracked baseline changes")
    tools = [bins / (n + (".exe" if os.name == "nt" else "")) for n in ("lean", "leanchecker")]
    version = subprocess.check_output([tools[0], "--version"], text=True).strip()
    require(re.search(r"\bversion 4\.34\.1,.*commit 5045d0056413266e57c625dcd7c365b10e377c52", version),
            f"Unexpected toolchain: {version}")
    paths, cache = [], {}
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    for dep in manifest["packages"]:
        name = dep["name"]
        folder = packages / name
        require(git(folder, "rev-parse", "HEAD") == dep["rev"], f"Wrong revision: {name}")
        require(not git(folder, "diff", "HEAD", "--name-only", "--", "*.lean"),
                f"Modified sources: {name}")
        lib = folder / ".lake/build/lib/lean"
        if name == "Cli" and not lib.exists():
            continue
        require(lib.is_dir() and not (lib / "Maths").exists() and not (lib / "Maths.olean").exists(),
                f"Invalid dependency library: {lib}")
        paths.append(lib)
        files = {p.relative_to(lib).as_posix(): sha(p) for p in lib.rglob("*")
                 if p.is_file() and p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir"))}
        require(files, f"Empty package: {name}")
        cache[name] = {"revision": dep["rev"], "files": len(files), "digest": digest(encode(files))}
    run = dict(graph=GRAPH, baseline=revision, version=version, packages=cache, pins=PINS,
               tools={p.name: sha(p) for p in tools}, harness=sha(Path(__file__)),
               options=["-DautoImplicit=false", "-DwarningAsError=true"], lean_num_threads=1)
    return run, tools, paths


def validate_log(name, text):
    require([line for line in text.splitlines() if line.startswith("replaying ")] == ["replaying " + name]
            and text.splitlines()[-1:] == ["replaying " + name], f"Wrong replay: {name}")
    require(not re.search(r"PANIC|error:|uncaught exception|leanchecker found|declaration uses .?sorry\b",
                          text, re.I), f"Unsafe diagnostic: {name}")
    if name == TARGET:
        prefix = TARGET.removesuffix("FinalAssembly") + "Coverage.FinalAssembly."
        names = "classification criterion_suffices edge_deletion required end_to_end valid_rows".split()
        expected = {prefix + k: ["Classical.choice", "Quot.sound", "propext"] for k in names}
        found = re.findall(r"^AUDIT (\S+): \[([^\]]*)\]$", text, re.M)
        require(len(found) == len(expected) and
                {k: sorted(v.split(", ")) for k, v in found} == expected, "Final axiom audit failed")
    for line in text.splitlines():
        if line.startswith("AUDIT "):
            match = re.fullmatch(r"AUDIT (.+): \[([^\]]*)\]", line)
            require(match and (not match[2] or
                    set(match[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}),
                    f"Unexpected axiom report: {line}")
    warnings = text.count("warning:")
    require(warnings == 0, f"Unexpected warning: {name}")
    return warnings


def estimate(ancestors, records):
    # Unique completed objects only. Reserve 15 GiB per process for the tool and new declarations.
    return 15 * GIB + sum(records[k]["bytes"] for k in ancestors)


def available():
    if os.name == "nt":
        state = (ctypes.c_uint64 * 8)()
        state[0] = 64
        require(ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(state)), "Memory query failed")
        return state[4]  # available commit
    if sys.platform.startswith("linux"):
        fields = dict(re.findall(r"^(\w+):\s+(\d+)", Path("/proc/meminfo").read_text(), re.M))
        return 1024 * (int(fields["MemAvailable"]) + int(fields["SwapFree"]))
    return None


def invoke(cmd, cwd, env, stream):
    with subprocess.Popen(cmd, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT) as child:
        try:
            while child.poll() is None:
                try:
                    child.wait(timeout=4)
                except subprocess.TimeoutExpired:
                    free = available()
                    require(free is None or free >= 12 * GIB, "Memory reserve reached")
            require(child.returncode == 0, f"Exit {child.returncode}: {cmd}")
        except BaseException:
            if child.poll() is None:
                child.kill()
            raise


class Replay:
    def __init__(self, project, out, graph, tools, paths, run):
        self.project, self.out, self.graph = project, out, graph
        self.tools, self.key = tools, digest(encode(run))
        self.lib = out / "objects"
        self.env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [self.lib, *paths])),
                        LEAN_NUM_THREADS="1")
        self.closure = order_graph(graph)

    def files(self, name):
        return (self.lib / rel(name, ".olean"), self.out / "logs" / (name + ".txt"),
                self.out / "records" / (name + ".json"))

    def receipt(self, name, imports):
        obj, log, _ = self.files(name)
        row = self.graph[name]
        check_source(self.project, name, row)
        warnings = validate_log(name, log.read_text("utf-8"))
        return dict(run=self.key, name=name, src=row["src"], inputs=row["inputs"], imports=imports,
                    object=sha(obj), bytes=obj.stat().st_size, log=sha(log), warnings=warnings)

    def verify(self, complete):
        done = {}
        for directory, suffix in (("records", ".json"), ("logs", ".txt")):
            for path in (self.out / directory).iterdir():
                # A crash just before atomic publication can leave a .tmp file.
                incomplete = directory == "records" and path.suffix == ".tmp" and not complete
                require(path.is_file() and not path.is_symlink() and path.stem in self.graph
                        and (path.suffix == suffix or incomplete), f"Unexpected evidence: {path}")
        for name in self.closure:
            record = self.files(name)[2]
            if not record.exists():
                require(not complete, f"Missing receipt: {name}")
                continue
            require(all(k in done for k in self.graph[name]["imports"]), f"Missing import: {name}")
            imports = {k: done[k]["object"] for k in self.graph[name]["imports"]}
            row = self.receipt(name, imports)
            require(json.loads(record.read_bytes()) == row, f"Receipt mismatch: {name}")
            done[name] = row
        for path in self.lib.rglob("*"):
            if path.is_file():
                module = ".".join(path.relative_to(self.lib).with_suffix("").parts)
                require(module in self.graph and path == self.files(module)[0]
                        and (not complete or module in done), f"Unexpected object: {path}")
        return done

    def build_one(self, name, imports):
        check_source(self.project, name, self.graph[name])
        obj, log, record = self.files(name)
        obj.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=self.out / "staging") as stage, log.open("wb") as stream:
            temp = Path(stage) / (name + ".olean")
            invoke([self.tools[0], "-DautoImplicit=false", "-DwarningAsError=true", "-o", temp, rel(name)],
                   self.project, self.env, stream)
            require(list(Path(stage).iterdir()) == [temp], f"Expected a single new object: {name}")
            temp.replace(obj)
            invoke([self.tools[1], "-v", name], self.lib, self.env, stream)
        result = self.receipt(name, imports)
        tmp = record.with_suffix(".tmp")
        tmp.write_bytes(encode(result))
        tmp.replace(record)
        return result

    def build(self, jobs, budget):
        done = self.verify(False)
        pending = {n: set(self.graph[n]["imports"]) - done.keys() for n in self.closure if n not in done}
        score = dict.fromkeys(self.closure, 0)
        for ancestors in self.closure.values():
            for item in ancestors:
                score[item] += 1
        running = {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while pending or running:
                free = available()
                limit = min(budget, free - 12 * GIB) if free is not None else budget
                ready = sorted((n for n in pending if not pending[n]), key=lambda n: (-score[n], n))
                # Serialize large non-Hybrid generators and large joins. Keep
                # inexpensive rows parallel, even with a large ready queue.
                if any(exclusive for _, exclusive in running.values()):
                    ready = []
                for name in ready:
                    if len(running) >= jobs:
                        break
                    need = estimate(self.closure[name], done)
                    exclusive = need > 40 * GIB or "ProfileAUVWProof" in name or (
                        ".Hybrid." not in name and (self.project / rel(name)).stat().st_size > 250000)
                    if exclusive and running:
                        break
                    if sum(cost for cost, _ in running.values()) + need > limit:
                        continue
                    imports = {k: done[k]["object"] for k in self.graph[name]["imports"]}
                    print(f"START {name} ({need / GIB:.2f} GiB reserved)", flush=True)
                    running[pool.submit(self.build_one, name, imports)] = (need, exclusive)
                    del pending[name]
                    if exclusive:
                        break
                if not running:
                    smallest = min(estimate(self.closure[n], done) for n in ready)
                    raise RuntimeError(f"Blocked: need {smallest / GIB:.2f} GiB, "
                                       f"usable budget {limit / GIB:.2f} GiB. Resume with enough memory.")
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    del running[future]
                    result = future.result()
                    name = result["name"]
                    done[name] = result
                    for deps in pending.values():
                        deps.discard(name)
                    print(f"PASS {len(done)}/{len(self.graph)} {name}", flush=True)
        return self.verify(True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["plan", "build", "resume", "verify"])
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--toolchain-bin", type=Path)
    parser.add_argument("--packages", type=Path)
    parser.add_argument("--revision", required=True, help="Expected full Git commit ID")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--budget-gib", type=int, default=154)
    args = parser.parse_args()
    project = args.project.resolve()
    require(git(project, "rev-parse", "HEAD") == args.revision, "Wrong release revision")
    graph = freeze(project)
    closure = order_graph(graph)
    require(len(closure[TARGET]) + 1 == len(graph), "Incomplete closure")
    print(f"PLAN {len(graph)} modules, {sum(len(v['imports']) for v in graph.values())} imports, "
          f"{sum(len(v['inputs']) for v in graph.values())} input references. SHA-256 {GRAPH}", flush=True)
    if args.action == "plan":
        return
    require(args.jobs > 0 and args.budget_gib > 0, "Choose positive jobs and budget")
    require(args.toolchain_bin and args.packages and args.out, "Specify toolchain, packages and output")
    out = args.out.resolve()
    bins, packages = args.toolchain_bin.resolve(), args.packages.resolve()
    require(not any(out.is_relative_to(d) for d in (project, bins, packages)), "Use separate output")
    run, tools, paths = identity(project, bins, packages, args.revision)
    replay = Replay(project, out, graph, tools, paths, run)
    if args.action == "build":
        out.mkdir(parents=True)
        for folder in ("objects", "staging", "logs", "records"):
            (out / folder).mkdir()
        (out / "identity.json").write_bytes(encode(run))
        (out / "graph.json").write_bytes(encode(graph))
    lock = out / "active"
    lock.mkdir()
    try:
        require((out / "identity.json").read_bytes() == encode(run), "Build identity changed")
        require((out / "graph.json").read_bytes() == encode(graph), "Graph changed")
        if args.action == "verify":
            records = replay.verify(True)
        else:
            records = replay.build(args.jobs, args.budget_gib * GIB)
            require(identity(project, bins, packages, args.revision)[0] == run, "Build inputs changed during replay")
        print(f"VERIFIED {len(records)} modules, receipt digest {digest(encode(records))}", flush=True)
    finally:
        lock.rmdir()


if __name__ == "__main__":
    main()
