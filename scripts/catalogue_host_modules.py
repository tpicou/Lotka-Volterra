"""Print the catalogue theorem's project modules in dependency order."""
from graphlib import TopologicalSorter
from pathlib import Path
import re

from check_sources import scrub

ROOT = Path(__file__).resolve().parents[1]
THEOREM = "Maths.SixSpeciesClassification.CatalogueHostFailure"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\n]+)", re.M)


def modules():
    dependencies = {}
    pending = [THEOREM]
    while pending:
        module = pending.pop()
        if module in dependencies:
            continue
        path = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        imports = IMPORT.findall(scrub(path.read_text(encoding="utf-8-sig")))
        direct = [child for line in imports for child in line.split() if child.startswith("Maths.")]
        dependencies[module] = direct
        pending.extend(direct)
    return TopologicalSorter(dependencies).static_order()


if __name__ == "__main__":
    for name in modules():
        print(name)
