"""Check the row keys and Lean theorem references in the obstruction index."""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "research/six-species-classification"
LEAN = ROOT / "Maths/SixSpeciesClassification"


def rows(name):
    with (DATA / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def main():
    catalogue = rows("minimal-obstructions.tsv")
    status = rows("obstruction-status.tsv")
    names = [s["name"] for s in status]
    if names != [s["name"] for s in catalogue] or len(set(names)) != 49:
        raise SystemExit("Status must cover every printed catalogue row exactly once, in order.")
    modules = {"minimal_graph_failure": "CatalogueCycles",
               "named_catalogue_witnesses": "CatalogueWitnesses",
               "named_source_failures": "CatalogueSourceCycles",
               "named_w6_host_failure": "WitnessHosts"}
    for row in status:
        for column in ["graph_minimality", "exact_seed_failure", "all_admissible_six_species_hosts"]:
            declaration = row[column]
            if declaration == "open":
                continue
            source = (LEAN / (modules[declaration] + ".lean")).read_text(encoding="utf-8")
            if "theorem " + declaration + " " not in source:
                raise SystemExit(f"Missing declaration for {row['name']} in {column}")
    print(f"Matched {len(names)} signed catalogue rows and their indexed declaration names.")
    print("Seed endpoints:", sum(s["exact_seed_failure"] != "open" for s in status))
    print("Universal six-species host endpoints:", sum(s["all_admissible_six_species_hosts"] != "open" for s in status))


if __name__ == "__main__":
    main()
