"""Terminal60 population exclusion with literal B[4][3]=0."""

from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import runpy

import exact_polynomials
from downward_gate import bind_profile, physical_selection


# Displayed m is strictly positive. The flags record n>0 and p>0.
PROFILES = {
    (0x2ECC22148, 0x2C8002000): (False, True),
    (0x6A5509A20, 0x25100800): (True, False),
    (0x723D12160, 0x23802000): (True, True),
}
KEYS = frozenset(PROFILES)


def nonempty(pool):
    return [group for size in range(1, len(pool)+1) for group in combinations(pool, size)]


FAMILIES = frozenset(tuple(sorted((*source, 27, 57, *terminal)))
                     for source in nonempty((7, 15, 23))
                     for pool in ((44, 45, 46), (44, 46, 60))
                     for terminal in nonempty(pool))


@lru_cache(None)
def bindings():
    result = {}
    for key, (n, p) in PROFILES.items():
        rows = ("---000", "0-++0" + ("+" if p else "0"),
                "+0-" + ("+" if n else "0") + "0+", "0-0-+-", "+-00-0", "000+0-")
        result[key] = bind_profile(key, rows)
    return result


def eligible(key, active, record):
    return physical_selection(key, active, record, bindings()) in FAMILIES


@lru_cache(None)
def verify():
    folder = Path("continuation/downward-review-2026-11-29/terminal")
    proof = next(root / folder for root in Path(__file__).resolve().parents
                 if (root / folder / "verify.py").is_file())
    bound = {
        proof / "verify.py": "2ef586159a31c1ce145e18349166458fafb83854b36088cc8c35df1c40306d56",
        proof / "PROOF.md": "40ec18bf22da37a46d0c11e5fbd88cf1b7b2ef31f93d3396bea7ea3a821a4819",
        Path(exact_polynomials.__file__): "9b3cfc4a5fde1b054a2c6e7971df0d2d2ce4eab9378592ae6600cefd1d7a2246",
    }
    for path, digest in bound.items():
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Terminal k=0 theorem source changed: {path}")
    report = runpy.run_path(str(proof / "verify.py"))["verify"]()
    if report["status"] != "PASS" or report["checks"] != 127 or len(FAMILIES) != 77:
        raise ValueError("Incomplete terminal k=0 certificate")
    return report


def excludes(key, active, record):
    if not eligible(key, active, record):
        return False
    verify()
    return True
