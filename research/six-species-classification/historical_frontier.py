"""Reconstruct and authenticate the original 680 open classes at revision af26f80."""
import csv
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Later lookup tables are appended after this first endpoint certificate table.
FIRST = "endpoint-growth.tsv"

def keys(table):
    with (HERE / table).open(encoding="ascii", newline="") as stream:
        return {(int(r["support_hex"], 16), int(r["negative_hex"], 16))
                for r in csv.DictReader(stream, delimiter="\t")}

def certified_keys():
    inventory = (HERE / "canonical-tables.txt").read_text(encoding="ascii").splitlines()
    return set().union(*(keys(table) for table in inventory[inventory.index(FIRST):]))

def original_keys():
    result = sorted(keys("unresolved-6.tsv") | certified_keys())
    encoded = "".join(f"{g:x}\t{n:x}\n" for g, n in result).encode("ascii")
    if len(result) != 680 or sha256(encoded).hexdigest() != "9a1afd53ef46c153e4d4ed4579a57cb41459683a9806704e7793af29d0cc2876":
        raise ValueError("Class representatives differ from the original 680-pattern cohort")
    return tuple(result)
