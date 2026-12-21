"""Compare the release records with the checkout. Use --pdf to inspect both rendered tables."""
import argparse
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_elimination import PAPERS, check, closure

PROOF = "e96d54a685e62f3bbcd4cf03a542768bf6458aaa"


def require(ok, label):
    if not ok:
        raise ValueError(label)


def field(s, name):
    return re.search(r"^def " + name + r" .*:= !\[([^\]]+)\]", s, re.M)[1].split(",")


def warning_counts(log):
    # Count Lean diagnostic headers, never follow-up hints ending in "warning:".
    paths = re.findall(r"^(.+)\.lean:\d+:\d+: warning:", log, re.M)
    return Counter(p.replace("\\", ".").replace("/", ".") for p in paths)


def table(paper, folder):
    import pypdf
    doc = pypdf.PdfReader(folder / "paper.pdf")
    require(len(doc.pages) == 7, "Unexpected pagination")
    urls = {a.get_object()["/A"]["/URI"]
            for p in doc.pages for a in p.get("/Annots", [])
            if "/A" in a.get_object() and "/URI" in a.get_object()["/A"]}
    prefix = "https://github.com/tpicou/Lotka-Volterra/blob/"
    paths = {url[len(prefix):] for url in urls if url.startswith(prefix)}
    require(len(paths) == {5: 15, 4: 22}[paper], "Unexpected number of repository links")
    for item in paths:
        rev, path = item.split("/", 1)
        if path == "research/six-species-classification/paper.pdf":
            require(rev == "749eb8efaf919fa9c36c0bba81169bef29039628", path)
        else:
            folder_prefix = "research/lotka-volterra-elimination/"
            require(rev == PROOF and path.startswith(folder_prefix), item)
            require((ROOT / path.removeprefix(folder_prefix)).is_file(), item)
    # The two articles place Table 1 on different pages. Keep the rows and caption together.
    caption = "\nTable 1. "
    pages = [page.extract_text() for page in doc.pages]
    require(sum(text.count(caption) for text in pages) == 1, "Missing or duplicate Table 1 caption")
    content = next(text for text in pages if caption in text)
    content = content.split(caption, 1)[0].replace("−", "-")
    if paper == 5:
        example = (ROOT / "Maths/LotkaVolterraSurvivingWeights/SchurSynthesisExamples.lean").read_text("utf8")
        block = example.split("theorem printed_scores :", 1)[1].split(":= by", 1)[0]
        scores = re.findall(r"\.r = (-?\d+)", block)
        require(len(scores) == 3 and re.findall(r"passes\s+(-?\d+)", content) == scores, "Origin scores")
        require("Computed (" + ", ".join(field(example, "chosen")) + ")" in content, "Computed vector")
    else:
        src = (ROOT / "Maths/LotkaVolterraRelayReduction/CatalogueSupports.lean").read_text("utf8")
        cases = [x.removeprefix("Case").removesuffix(".data") for x in field(src, "table")]
        rows = [line.split() for line in content.split("Min. rate", 1)[1].strip().splitlines()]
        expected = list(zip(cases, *(field(src, k) for k in ("pivots", "feasible", "negative", "minima")), strict=True))
        require(len(rows) == 7 and rows == [list(row) + ["1"] for row in expected], "Support table")
    print(f"Paper {paper} matched the printed table and {len(paths)} repository link targets")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="Requires pypdf")
    args = parser.parse_args()
    require(Path.cwd().resolve() == ROOT, "Run this from the standalone project root")
    for line in (HERE / "SHA256SUMS").read_text("utf8").splitlines():
        digest, file = line.split("  ", 1)
        require(hashlib.sha256((ROOT / file).read_bytes()).hexdigest() == digest, file)
    for paper, (group, slug, reader, count, _) in PAPERS.items():
        folder = ROOT / "research" / ("lotka-volterra-" + slug)
        logs = HERE / f"paper-{paper}"
        check(paper, logs)
        src = folder / (reader + ".lean")
        expected = re.findall(r"^#print axioms (\S+)", src.read_text("utf8"), re.M)
        got = re.findall(r"^'([^']+)' depends on axioms:", (logs / "statements.txt").read_text("utf8"), re.M)
        for n, m in zip(expected, got, strict=True):
            require(m == n or m.endswith("." + n), n)
        with (logs / "build.tsv").open(encoding="utf8", newline="") as f:
            rows = list(csv.DictReader(f, delimiter="\t"))
        modules = closure("Maths.LotkaVolterra" + group)
        require(len(rows) == count + 1 and {r["module"] for r in rows} == modules | {reader}, group)
        warnings = warning_counts((logs / "compiler.txt").read_text("utf8"))
        require(not warnings, f"Unexpected compiler warnings for paper {paper}")
        for log in logs.glob("*.txt"):
            require("warning:" not in log.read_text("utf8"), log.name)
        for r in rows:
            name = r["module"]
            require(int(r["warnings"]) == warnings[name], f"Incorrect warning count for {name}")
            path = src if name == reader else Path(*name.split(".")).with_suffix(".lean")
            require(r["status"] == "0" and hashlib.sha256(path.read_bytes()).hexdigest() == r["source_sha256"], path)
        print(f"Paper {paper} matched {warnings.total()} compiler warnings")
        if args.pdf:
            table(paper, folder)


if __name__ == "__main__":
    main()
