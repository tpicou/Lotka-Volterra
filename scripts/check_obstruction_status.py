"""Check the row keys and Lean theorem references in the obstruction index."""
import csv
from pathlib import Path
import re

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
               "named_w6_host_failure": "WitnessHosts",
               "motif_seed_failure": "Hosts/MotifHostTheorems",
               "motif_host_failure": "Hosts/MotifHostTheorems",
               "relay_seed_failure": "Hosts/RelayHostTheorems",
               "relay_host_failure": "Hosts/RelayHostTheorems",
               "seed_failure": "Hosts/FourHostTheorems",
               "F1_host_failure": "Hosts/FourHostTheorems",
               "F2_host_failure": "Hosts/FourHostTheorems",
               "N1_host_failure": "Hosts/CycleHostTheorems",
               "N2_host_failure": "Hosts/CycleHostTheorems",
               "T1_host_failure": "Hosts/SchurHostTheorems",
               "T2_host_failure": "Hosts/SchurHostTheorems",
               "c1_seed_failure": "Hosts/MotifClone",
               "c1_host_failure": "Hosts/C1AllHosts",
               "B1_not_qualitatively_permanent": "Hosts/B1Nonpermanence",
               "B1_host_failure": "Hosts/B1Hosts"}
    seeds = {row["name"]: row for row in catalogue}
    for row in status:
        name = row["name"]
        if name == "M1-out2-5-pos":
            host = "named_w6_host_failure"
        elif seeds[name]["family"] == "Relay":
            host = "relay_host_failure"
        elif name in {"M1", "M2", "M3", "M4"}:
            host = "motif_host_failure"
        elif name == "C1":
            host = "c1_host_failure"
        else:
            host = name + "_host_failure"
        if row["all_admissible_six_species_hosts"] != host:
            raise SystemExit(f"Unexpected host theorem for {name}")
        for column in ["graph_minimality", "exact_seed_failure", "all_admissible_six_species_hosts"]:
            declaration = row[column]
            source = (LEAN / (modules[declaration] + ".lean")).read_text(encoding="utf-8")
            if not re.search(rf"^theorem {re.escape(declaration)}\b", source, re.M):
                raise SystemExit(f"Missing declaration for {row['name']} in {column}")
    print(f"Matched {len(names)} signed catalogue rows and their indexed declaration names.")
    print("Seed endpoints:", sum(s["exact_seed_failure"] != "open" for s in status))
    print("Universal six-species host endpoints:", sum(s["all_admissible_six_species_hosts"] != "open" for s in status))


if __name__ == "__main__":
    main()
