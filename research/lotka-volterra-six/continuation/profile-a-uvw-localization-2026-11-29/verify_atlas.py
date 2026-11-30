"""Compare the seven Lean root lists with the archived classifier output in scanner order."""
import csv
from itertools import permutations
from pathlib import Path

from check_localization import FACES, SPECIES, atlas_rows, contains, displayed_matrix


ARCHIVES = Path(__file__).resolve().parents[1]
KEYS = {
    "w": "66a903320:268000300", "u": "1e9530a20:140500800",
    "v": "4e5509a20:440500800", "uv": "2e5c58920:240018800",
    "uw": "3639b0520:140900500", "vw": "663d12160:440c12000",
    "uvw": "5698f2620:440030600",
}


def displayed_to_canonical(pattern, key):
    support, negative = (int(x, 16) for x in key.split(":"))
    matrix = displayed_matrix(pattern)

    def sign(i, j):
        bit = 6 * j + i
        return -1 if i == j or contains(negative, bit) else int(contains(support, bit))

    perm, = (p for p in permutations(SPECIES)
             if all(matrix[i][j] == sign(p[i], p[j]) for i in SPECIES for j in SPECIES))
    return perm


def archive_file(pattern, key):
    if pattern == "w":
        return ARCHIVES / "profile-a-w-2026-11-28/coverage/verified/fresh-scopes.tsv"
    family = "profile-a-uvw" if "w" in pattern else "profile-a-family"
    return (ARCHIVES / f"{family}-2026-11-28/coverage/verified"
            / key.replace(":", "-") / "fresh-scopes.tsv")


def parse_record(record):
    vertices, positive, nonpositive = record.split(":")
    return int(vertices, 16), [int(x, 16) for x in positive.split("+")], [
        int(x, 16) for x in nonpositive.split("+")]


def component(root, records):
    """Close the root cycle under intersecting cycles compatible with its sign constraints."""
    vertices, positive, weak = root
    compatible = [mask for mask, pos, nonpos in records
                  if not any(a & b for a, b in zip(positive, nonpos, strict=True))
                  and not any(a & b for a, b in zip(weak, pos, strict=True))]
    while True:
        before = vertices
        for mask in compatible:
            if mask & vertices:
                vertices |= mask
        if vertices == before:
            return vertices


def verify(pattern, key):
    perm = displayed_to_canonical(pattern, key)
    canonical_faces = [sum(1 << perm[i] for i in SPECIES if contains(s, i)) for s in FACES]
    with archive_file(pattern, key).open(encoding="utf-8", newline="") as stream:
        row, = csv.DictReader(stream, delimiter="\t")
    if (row["support_hex"], row["negative_hex"]) != tuple(key.split(":")):
        raise ValueError(f"{pattern}: archive belongs to another classifier key")
    roots = [parse_record(record) for record in row["cycle_support_masks"].split(",")]
    selections = 0
    for index, (record, actual) in enumerate(zip(roots, atlas_rows(pattern), strict=True)):
        vertices = component(record, roots)
        faces = {s for s in FACES if contains(vertices, canonical_faces[s])}
        _, pos, weak = record
        gains = [[s for s in sorted(faces) if not contains(s, i)
                  and contains(pos[perm[i]], canonical_faces[s])] for i in SPECIES]
        flag = 35 in faces and contains(weak[perm[2]], canonical_faces[35])
        if actual != (faces, gains, flag):
            raise ValueError(f"{pattern}: faces, gains or weak flag differ at root {index}")
        selections += (1 << len(faces)) - 1
    return len(roots), selections


if __name__ == "__main__":
    for pattern, key in KEYS.items():
        roots, selections = verify(pattern, key)
        print(f"{pattern}: {roots} archived roots, {selections} nonempty selections")
