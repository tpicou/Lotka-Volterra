"""Match the 680 Lean keys to certificate tables, maximal hosts and separate family proofs."""
import argparse
import csv
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
import re
import sys

from classify import classify
from frontier_cover import compatible_columns, covered_cases, parse, recipient_pattern
from historical_frontier import FIRST, keys, original_keys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "Maths" / "SixSpeciesClassification"


COHORT_INPUT = HERE / "ring-rows" / "cohort.tsv"
COHORT_SHA256 = "98248eff4ab22554d0d7b74f8aacfde3f855bfacbe8cd3181f4c89cd5d395815"


def representative_score(key):
    """Reconstruct CertificateOrbits.keyScore in Lean's input order."""
    pattern = recipient_pattern(*key)
    rows = parse(pattern)
    # Recover both masks from the recipient rows, including every zero.
    masks = tuple(sum(1 << (6*j + i) for i in range(6) for j in range(6)
                      if i != j and rows[i][j] in signs) for signs in ("+-", "-"))
    if masks != key or classify(pattern, minimal_rule=True)["verdict"] != "qualitatively permanent":
        raise ValueError(f"Invalid or rejected cohort representative {key}")
    codes = [["0+-".index(s) for s in row] for row in rows]
    weights = [[(1 + codes[i][j] + 3 * codes[j][i])**2 for j in range(6)] for i in range(6)]
    degrees = list(map(sum, weights))
    return sum(sum(w*d for w, d in zip(row, degrees))**2 for row in weights)


def check_cohort(cohort):
    # The default checkout can reconstruct the exact file before the proof
    # inputs are installed. Compare the installed bytes too when present.
    rows = sorted(cohort, key=representative_score)
    data = ("support_hex\tnegative_hex\n" +
            "".join(f"{g:x}\t{n:x}\n" for g, n in rows)).encode("ascii")
    if sha256(data).hexdigest() != COHORT_SHA256:
        raise ValueError("Reconstructed keys differ from the pinned CertificateOrbits input")
    if COHORT_INPUT.exists() and COHORT_INPUT.read_bytes() != data:
        raise ValueError("Installed CertificateOrbits input differs from the reconstructed keys")


def declaration(module, name):
    source = (LEAN / f"{module}.lean").read_text(encoding="utf8")
    match = re.search(rf"^def {name}\b.*?(?=\n(?:\n|def )|\Z)", source, re.M | re.S)
    if not match:
        raise ValueError(f"Missing key declaration {module}.{name}")
    return match.group()


def endpoints():
    result = {}
    base = tuple(int(declaration("ProfileACanonical", name).split(":=")[1], 16)
                 for name in ("supportKey", "negativeKey"))
    result[base] = "ProfileAPermanence.profile_a_end_to_end"
    families = (
        ("ProfileAUVWRealization", "keys", 7, "ProfileAUVWPermanence.qualitatively_permanent"),
        ("AveragedFamilyPermanence", "keys", 8, "AveragedFamilyPermanence.canonical_end_to_end"),
        ("DistinctCensus", "keys", 16, "DistinctPermanence.canonical_end_to_end"),
        ("OrderedLossFamily", "censusKey", 4, "OrderedLossPermanence.canonical_end_to_end"),
    )
    for module, name, count, theorem in families:
        entries = re.findall(r"\(0x([0-9a-f]+),\s*0x([0-9a-f]+)\)", declaration(module, name))
        if len(entries) != count:
            raise ValueError(f"Expected {count} keys in {module}.{name}")
        for support, negative in entries:
            key = (int(support, 16), int(negative, 16))
            if key in result:
                raise ValueError(f"Overlapping endpoint registrations for {key}")
            result[key] = theorem
    return result


def host_memberships(cohort):
    records = [dict(support_hex=hex(g), negative_hex=hex(n), pattern=recipient_pattern(g, n))
               for g, n in cohort]
    columns = compatible_columns(records)
    orders = list(permutations(range(6)))
    all_cases = (1 << len(cohort)) - 1
    hosts = [[] for _ in cohort]
    for number, host in enumerate((HERE / "maximal-6.txt").read_text().splitlines(), 1):
        matched = covered_cases(parse(host), columns, orders, all_cases)
        while matched:
            bit = matched & -matched
            hosts[bit.bit_length() - 1].append(number)
            matched ^= bit
    if not all(hosts):
        raise ValueError("A cohort member has no maximal host")
    return dict(zip(cohort, hosts))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--classes", action="store_true", help="emit the full class-level TSV")
    args = parser.parse_args()
    cohort = original_keys()
    check_cohort(cohort)
    formal = endpoints()
    if formal.keys() - set(cohort):
        raise ValueError("An endpoint key lies outside the cohort")
    inventory = (HERE / "canonical-tables.txt").read_text().splitlines()
    tables = {t: keys(t) for t in inventory[inventory.index(FIRST):]}
    if set(cohort) - set().union(*tables.values()):
        raise ValueError("A cohort member has no exact certificate")
    hosts = host_memberships(cohort)
    output = StringIO()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(("support_hex", "negative_hex", "lean_cohort_theorem", "separate_family_theorem",
                     "certificate_tables", "maximal_host_lines"))
    for g, n in cohort:
        key = g, n
        writer.writerow((f"{g:x}", f"{n:x}", "Hybrid.Combined680.classes", formal.get(key, ""),
                         ",".join(t for t, records in tables.items() if key in records),
                         ",".join(map(str, hosts[key]))))
    if args.classes:
        sys.stdout.write(output.getvalue())
        return
    if (HERE / "lean-coverage.tsv").read_text(encoding="ascii") != output.getvalue():
        raise ValueError("Class index differs from recomputation; regenerate with --classes")

    print(f"{len(cohort)} keys match the pinned input to Hybrid.Combined680.classes")
    print(f"{len(formal)} classes have separately indexed family theorems")
    other = set(cohort) - formal.keys()
    print(f"{len(other)} classes have no separate family proof indexed")
    print("Host and certificate statistics below concern only this latter group")
    active = {h for key in other for h in hosts[key]}
    required = {hosts[k][0] for k in other if len(hosts[k]) == 1}
    print(f"{len(required)} of {len(active)} intersecting maximal hosts have classes exclusive to them")
    counts = {h: sum(h in hosts[k] for k in other) for h in active}
    for h in sorted(counts, key=lambda h: (-counts[h], h)):
        exclusive = sum(hosts[k] == [h] for k in other)
        print(f"host {h:3}: {counts[h]:3} classes, {exclusive:3} exclusive")
    ordered = tables["ordered-mixtures.tsv"]
    whole_hosts = {h for h in required if all(key in ordered for key in other if h in hosts[key])}
    covered = sum(bool(whole_hosts.intersection(hosts[key])) for key in other)
    print(f"All members in this group belonging to hosts {sorted(whole_hosts)} have ordered-mixture certificates")
    print(f"These hosts cover {covered} distinct classes in this group")
    print("Classes in this group by certificate table (membership can overlap)")
    for table, count in sorted(((t, len(other & records)) for t, records in tables.items()),
                               key=lambda item: -item[1]):
        if count:
            print(f"{count:3}  {table}")


if __name__ == "__main__":
    main()
