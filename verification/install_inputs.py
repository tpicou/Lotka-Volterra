"""Install the pinned classification inputs from a local directory of ZIP files."""
import argparse
import csv
import os
from pathlib import Path
import stat
import tempfile
import zipfile

from package_inputs import content, paths, sha

ROOT = Path(__file__).resolve().parents[1]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def destination(root, name):
    target = root / name
    require(target.resolve() == target and target.is_relative_to(root), f"Redirected path: {name}")
    return target


def publish(root, name, data, row):
    target = destination(root, name)
    if target.exists():
        content(root, row)
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(data)
            f.close()
            # Publish only a complete file and never replace an existing one.
            os.link(tmp, target)
        finally:
            f.close()
            tmp.unlink(missing_ok=True)


def archives():
    rows = list(csv.DictReader(Path(__file__).with_name("archives.tsv").read_text("ascii").splitlines(),
                               delimiter="\t"))
    require([r["name"] for r in rows] == [f"six-inputs-{i:02}.zip" for i in range(1, 16)],
            "Unexpected archive manifest")
    return rows


def validate(directory, wanted, write=False):
    pending = wanted.copy()
    for archive in archives():
        path = directory / archive["name"]
        require(path.stat().st_size == int(archive["bytes"]) and
                sha(path.read_bytes()) == archive["sha256"], f"Wrong archive: {path}")
        with zipfile.ZipFile(path) as z:
            for item in z.infolist():
                name = item.orig_filename
                require(name == item.filename and name in pending and
                        stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG),
                        f"Unlisted, duplicate or unsafe member: {name}")
                row = pending.pop(name)
                require(item.file_size == int(row["bytes"]), f"Wrong size: {name}")
                data = z.read(item)
                require(len(data) == item.file_size and sha(data) == row["sha256"], f"Wrong data: {name}")
                if write:
                    publish(ROOT, name, data, row)
    require(not pending, f"Missing {len(pending)} files")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-source", action="store_true")
    mode.add_argument("--archives", type=Path)
    args = parser.parse_args()
    manifest = paths()
    wanted = {n: r for n, r in manifest.items() if r["kind"] == "input" and r["public_action"] == "add"}
    require(len(wanted) == 4201 and all(n.startswith("research/six-species-classification/")
                                       for n in wanted), "Wrong input set")
    archives()
    for name, row in manifest.items():
        target = destination(ROOT, name)
        if name not in wanted or target.exists():
            content(ROOT, row)
    print("Verified 2980 source-tree files and any existing inputs")
    if args.archives:
        validate(args.archives, wanted)
        validate(args.archives, wanted, write=True)
        for row in wanted.values():
            content(ROOT, row)
        print("Verified all 4201 additional inputs in 15 archives and on disk")


if __name__ == "__main__":
    main()
