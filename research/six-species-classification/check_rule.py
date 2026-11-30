"""Regression checks for the published single-matrix rules, using exact arithmetic."""
import csv
from pathlib import Path
from runpy import run_path

from anchored_graph import canonical_masks
from classify import (FAST_OBSTRUCTIONS, MOTIFS, NEW_OBSTRUCTIONS, RELAYS, SIX, TERMINAL_OBSTRUCTIONS, certified_mask_tables, classify, components, embedding,
                      matching_certificate, positive_block)
from relay import relay_patterns


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def relabel(pattern, order):
    rows = pattern.split("/")
    return "/".join("".join(rows[i][j] for j in order) for i in order)


def with_singleton(pattern):
    return "/".join([*(row + "0" for row in pattern.split("/")), "00000-"])


def main():
    check(RELAYS == relay_patterns(), "Stored relay patterns differ from enumeration.")
    controls = [
        ("-000-+/0-++--/00-+--/000---/+000-+/0+++--", "resource-rank.tsv", "7ef9a2810", "3af000000"),
        ("-00+0+/0-+00+/00-0++/000--+/+00+-0/0--0--", "resource-rank.tsv", "3ec462810", "28020800"),
        ("-0+00-/0-0-+0/00-00-/0+0-++/0000-+/+0+---", "coordinate-deficits.tsv", "76a8a1220", "160880000"),
    ]
    for original, table, support, negative_mask in controls:
        for pattern in (original, relabel(original, (5, 3, 2, 4, 0, 1))):
            result = classify(pattern)
            check(result["verdict"] == "qualitatively permanent", "Coordinate deficit test")
            masks = canonical_masks(pattern.split("/"))
            check(masks == (int(support, 16), int(negative_mask, 16))
                  and certified_mask_tables().get(masks) == table,
                  "Canonical certificate or relabelling is missing")

    new = {**NEW_OBSTRUCTIONS, **FAST_OBSTRUCTIONS, **TERMINAL_OBSTRUCTIONS}
    negative = [SIX, *(with_singleton(p) for p in MOTIFS), *RELAYS.values(), *new.values()]
    for pat in negative:
        result = classify(relabel(pat, (2, 0, 4, 3, 5, 1)))
        check(result["verdict"] == "not qualitatively permanent", pat)
        rows = pat.split("/")
        check(not matching_certificate(rows, range(6)), "Negative/positive test overlap: " + pat)
    for name, pat in new.items():
        rows = pat.split("/")
        old_patterns = [*MOTIFS, SIX, *RELAYS.values(), *(other for other in new.values() if other != pat)]
        check(not any(embedding(old, rows) for old in old_patterns),
              "Earlier seed already covers " + name)
        check(classify(relabel(pat, (4, 0, 5, 2, 1, 3))).get("motif") == name,
              "Wrong new obstruction under relabelling: " + name)
    seeds = {f"M{k}": pat for k, pat in enumerate(MOTIFS, 1)}
    for name, pat in RELAYS.items():
        earlier = [*MOTIFS, *(q for q in RELAYS.values() if q != pat)]
        if not any(embedding(q, pat.split("/")) for q in earlier):
            seeds[name] = pat
    seeds.update(new)
    check(len(seeds) == 43 + len(FAST_OBSTRUCTIONS) + len(TERMINAL_OBSTRUCTIONS),
          "Unexpected minimal obstruction count.")
    with Path(__file__).with_name("minimal-obstructions.tsv").open(encoding="ascii", newline="") as stream:
        catalogue = list(csv.DictReader(stream, delimiter="\t"))
    published = [(row["name"], row["family"], row["recipient_rows"]) for row in catalogue]
    expected = [(name, "Six-species witness" if name in new else "Relay" if name in RELAYS
                 else "Five-species motif", pattern) for name, pattern in seeds.items()]
    check(published == expected, "Published obstruction catalogue disagrees with the deletion audit")
    tested = 0
    for name, pat in seeds.items():
        rows = pat.split("/")
        arcs = [(i, j) for i in range(len(rows)) for j in range(len(rows))
                if i != j and rows[i][j] != "0"]
        for mask in range((1 << len(arcs)) - 1):
            tested += 1
            sub = [list(row) for row in rows]
            for k, (i, j) in enumerate(arcs):
                if not mask & (1 << k):
                    sub[i][j] = "0"
            # Deletion preserves the cycle-sign condition. Every component here
            # must carry its own constructive permanence proof.
            for block in components(sub):
                cert = positive_block(sub, block)
                check(cert["criterion"] != "unresolved", f"{name}, retained arc mask {mask}")
    fast_deletions = sum((1 << (sum(c != "0" for c in pat.replace("/", "")) - 6)) - 1
                         for pat in (*FAST_OBSTRUCTIONS.values(), *TERMINAL_OBSTRUCTIONS.values()))
    check(tested == 15189 + fast_deletions, "Unexpected number of proper edge subsets.")

    check(classify("-+0000/+-0000/00-000/000-00/0000-0/00000-")["criterion"]
          == "HKS cycle violation", "Positive cycle")
    flower = "-0000+/0-000+/00-0+0/0-0-00/-000-0/00++0-"
    check(classify(flower)["verdict"] == "qualitatively permanent", "Seven-arc example")
    for pat in (with_singleton("-000-/0-00+/00-+0/+-0-0/00++-"),
                "-0000-/0-000-/00-0+0/000---/00-+-0/++++0-"):
        for variant in (pat, relabel(pat, (4, 0, 5, 2, 1, 3))):
            result = classify(variant)
            check(result["verdict"] == "qualitatively permanent", pat)
            check(any(b["criterion"] == "growth signs and saturated-support matching"
                      for b in result["blocks"]), "Expected a matching certificate.")

    from historical_frontier import certified_keys, original_keys
    from unresolved import recipient_pattern
    frontier_keys = certified_keys()
    for g, n in frontier_keys:
        pattern = recipient_pattern(g, n)
        for variant in (pattern, relabel(pattern, (3, 1, 5, 2, 0, 4))):
            check(classify(variant)["verdict"] == "qualitatively permanent",
                  f"Frontier certificate lookup failed on {g:x}/{n:x}")

    for g, n in original_keys():
        pattern = relabel(recipient_pattern(g, n), (1, 5, 3, 2, 4, 0))
        expected = "qualitatively permanent" if (g, n) in frontier_keys else "unresolved"
        check(classify(pattern, minimal_rule=True)["verdict"] == expected,
              f"Signed-subgraph rule disagrees on {g:x}/{n:x}")
    for pattern in negative:
        check(classify(pattern, minimal_rule=True)["verdict"] == "not qualitatively permanent",
              "Signed-subgraph rule missed a certified obstruction")
    check(classify(flower, minimal_rule=True)["verdict"] == "qualitatively permanent",
          "Signed-subgraph rule missed the seven-arc positive control")

    prior = run_path(str(Path(__file__).resolve().parents[1] / "counterexample" / "verify.py"))
    model = [[-1 if i == j else 0 for j in range(6)] for i in range(6)]
    for i, j, value in ((1, 6, 5), (2, 6, 4), (3, 5, 2), (4, 2, -3),
                        (5, 1, -5), (6, 3, 3), (6, 4, 5)):
        model[i-1][j-1] = value
    r = [-sum(row) for row in model]
    check(r == [-4, -3, -1, 4, 6, -7], "Interior equilibrium in seven-arc example")
    rates = []
    for support, blocked in (({1, 2, 4, 5}, 3), ({0, 3, 5}, 4)):
        point, invasion = prior["equilibrium"](model, r, support)
        rates.append(invasion)
        check(all(point[j] > 0 for j in support) and invasion[blocked] == -299,
              "Incorrect seven-arc blocking equilibrium.")
    mixture = [299 * a + 4 * b + 6 * c for a, b, c in zip(r, *rates)]
    check(mixture == [-692, -603, -305, 0, 0, -2093],
          "Incorrect obstruction to a common weighted average.")
    print("Relay encodings, negative controls, matching examples, relabellings, the "
          f"seven-arc example, {len(frontier_keys)} frontier certificates and all {tested:,} proper edge subsets of {len(seeds)} obstructions passed.")


if __name__ == "__main__":
    main()
