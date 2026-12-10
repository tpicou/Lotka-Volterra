"""Check the review fingerprints of the ecological statement and signed catalogue."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "research/six-species-classification/definition-lock.json"
# Top-level boundaries for the pinned Lean declarations. Include the complete
# body of a definition, including blank lines before indented continuations.
BOUNDARY = re.compile(r"^(?=(?:private |protected |noncomputable )?(?:def |abbrev |theorem |lemma |structure |attribute |instance |namespace |open |end\b|elab |set_option |import |/-|@\[))", re.M)


def extract(source, start):
    if start == "@file":
        return source
    hits = list(re.finditer("^" + re.escape(start) + r"(?=\s|$)", source, re.M))
    if len(hits) != 1:
        raise ValueError(f"expected one declaration starting with {start!r}, found {len(hits)}")
    first = hits[0].start()
    end = BOUNDARY.search(source, hits[0].end())
    block = source[first:end.start() if end else len(source)].rstrip()
    if start.startswith("theorem "):
        signature, sep, _ = block.partition(" := by")
        if not sep:
            raise ValueError(f"missing theorem body delimiter for {start}")
        return signature
    return block


def fingerprint(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def check():
    locked = json.loads(LOCK.read_text(encoding="utf-8"))
    errors = []
    for path, entries in locked["files"].items():
        source = (ROOT / path).read_text(encoding="utf-8")
        for start, digest in entries.items():
            if fingerprint(extract(source, start)) != digest:
                errors.append(f"{path} | {start}")
    if errors:
        raise SystemExit("Author review required for changed definition(s) or data:\n" + "\n".join(errors))
    total = sum(map(len, locked["files"].values()))
    print(f"Definition lock passed for {total} entries in {len(locked['files'])} files.")


if __name__ == "__main__":
    check()
