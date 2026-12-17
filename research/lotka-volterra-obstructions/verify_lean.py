"""Rebuild and kernel-replay every public Lean module used by the obstruction paper."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
ENTRY = "Maths.LotkaVolterraObstructions"
AUDIT = ENTRY + ".Audit"


def run(args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def package_revision(path):
    # Lean cache checkouts can be shallow, with a detached HEAD.
    head = path / ".git" / "HEAD"
    if head.is_file():
        revision = head.read_text().strip()
        if re.fullmatch(r"[0-9a-f]{40}", revision):
            return revision
    return run(["git", "-C", str(path), "rev-parse", "HEAD"],
               capture_output=True, text=True).stdout.strip()


def modules():
    """Collect this paper's imports, including the shared six-species lemmas."""
    ordered = {}
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        if name in visiting:
            raise ValueError(f"cycle in imports at {name}")
        visiting.add(name)
        path = ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        imports = set(re.findall(r"^(?:public )?import\s+(Maths\.[\w.]+)",
                                 path.read_text(encoding="utf8"), re.M))
        for dep in sorted(imports):
            visit(dep)
        visiting.remove(name)
        ordered[name] = (name, path, imports)

    visit(ENTRY)
    folder = ROOT.joinpath(*ENTRY.split("."))
    for path in folder.rglob("*.lean"):
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if name not in ordered:
            raise ValueError(f"{name} is missing from {ENTRY}'s imports")
    return list(ordered.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                        help="existing Lake package cache matching lake-manifest.json")
    parser.add_argument("--jobs", type=int, default=1, help="parallel Lean processes (default: 1)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    suffix = ".exe" if os.name == "nt" else ""
    if args.lean_bin:
        lean = str(args.lean_bin.resolve() / ("lean" + suffix))
        checker = str(args.lean_bin.resolve() / ("leanchecker" + suffix))
    else:
        lean = shutil.which("lean")
        if not lean:
            parser.error("install the pinned Lean toolchain or provide --lean-bin")
        # Use the actual toolchain; Elan can supply leanchecker without a PATH shim.
        prefix = Path(run([lean, "--print-prefix"], capture_output=True, text=True).stdout.strip())
        checker = str(prefix / "bin" / ("leanchecker" + suffix))
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = run([lean, "--version"], capture_output=True, text=True).stdout.strip()
    if f"version {pin}," not in version:
        raise ValueError(f"expected Lean {pin}, got {version}")
    print(version, flush=True)
    cache = args.packages.resolve()
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    libs = []
    for pkg in packages:
        checkout = cache / pkg["name"]
        if package_revision(checkout) != pkg["rev"]:
            raise ValueError(f"wrong revision of {pkg['name']}")
        lib = checkout / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            libs.append(str(lib))
    ordered = modules()
    audit = ROOT.joinpath(*AUDIT.split(".")).with_suffix(".lean").read_text(encoding="utf8")
    declared = re.search(r"^#audit_relay_modules (.+)$", audit, re.M)
    expected = {n for n, _, _ in ordered if n not in (ENTRY, AUDIT)}
    if not declared or set(declared[1].split()) != expected:
        raise ValueError("the axiom audit must cover every local proof module")
    with tempfile.TemporaryDirectory(prefix="lv-kernel-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + libs))
        env.setdefault("LEAN_NUM_THREADS", "2")

        def compile_one(item):
            name, source, _ = item
            dest = Path(tmp, *name.split(".")).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            print(f"Compiling {name}", flush=True)
            run([lean, "-DautoImplicit=false", "-DwarningAsError=true", "-o", str(dest), str(source.relative_to(ROOT))], env=env)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            done = set()
            while len(done) < len(ordered):
                ready = [item for item in ordered if item[0] not in done and item[2] <= done]
                list(pool.map(compile_one, ready))
                done.update(item[0] for item in ready)
            list(pool.map(lambda item: run([checker, "-v", item[0]], env=env), ordered))
    print(f"Clean build and kernel replay passed for all {len(ordered)} modules.", flush=True)


if __name__ == "__main__":
    main()
