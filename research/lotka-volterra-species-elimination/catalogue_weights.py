"""Replay the seven exact margins and compare the emitted rational certificates with Lean."""
import argparse
import json
import re
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MODULE = ROOT / "Maths" / "LotkaVolterraRelayReduction"
SAMPLES = ("2088412", "6289001", "8306138", "10460748", "10723052", "N1", "N2")


def solve(matrix, rhs):
    rows = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for col in range(len(rows)):
        pivot = next((j for j in range(col, len(rows)) if rows[j][col]), None)
        if pivot is None:
            raise ValueError("Singular support requires a separate certificate")
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rows[col] = [value / rows[col][col] for value in rows[col]]
        for j, row in enumerate(rows):
            if j != col:
                rows[j] = [a - row[col]*b for a, b in zip(row, rows[col])]
    return [row[-1] for row in rows]


def vector(text):
    return [Q(t.strip("()")) for t in text.split(",")]


def lean_vec(values):
    return "![" + ",".join(str(v) if Q(v).denominator == 1 else f"({v})" for v in values) + "]"


def models(folder):
    records = {}
    for manifest in ("witnesses-original.json", "witnesses-pruned.json"):
        for d in json.loads((folder / manifest).read_text(encoding="utf8")):
            records[str(d.get("sample", d.get("name")))] = d
    if set(records) != set(SAMPLES):
        raise ValueError("Unexpected catalogue manifest")
    return records


def faces(d):
    """Use the original manifest and the stored source weights without fitting new weights."""
    name = str(d.get("sample", d.get("name")))
    text = (MODULE / "Catalogue" / f"Sample{name}.lean").read_text(encoding="utf8")
    A = [list(map(Q, row)) for row in d["A"]]
    r = list(map(Q, d["r"]))
    cycle = [{i for i in range(len(r)) if mask & (1 << i)} for mask in d["cycle"]]
    pivot, = set.intersection(*cycle)
    stored_A = next(line for line in text.splitlines() if line.startswith("def A :"))
    declared_A = [vector(row) for row in re.findall(r"!\[([^\[\]]+)\]", stored_A)]
    declared_r = vector(re.search(r"def r [^\n]*?!\[([^\]]+)\]", text)[1])
    declared_p = int(re.search(r"def pivot [^\n]*? := (\d+)", text)[1])
    retained = [i for i in range(len(r)) if i != pivot]
    declared_keep = list(map(int, re.search(r"def keep [^\n]*?!\[([^\]]+)\]", text)[1].split(",")))
    if (A, r, pivot, retained) != (declared_A, declared_r, declared_p, declared_keep):
        raise ValueError(f"{name}: model coefficients or pivot labels differ from the manifest")
    for a, (src, dst) in enumerate(zip(cycle, cycle[1:] + cycle[:1]), 1):
        loser, = src - dst
        order = sorted(dst) + [loser]
        stored = re.search(rf"def source{a}Order [^\n]*?!\[([^\]]+)\]", text)
        if list(map(int, stored[1].split(","))) != order:
            raise ValueError(f"{name} edge {a}: source label mismatch")
        block = text.split(f"def source{a} : CertifiedFace.Input", 1)[1].split("  loss :=", 1)[0]
        weights = vector(re.search(r"weight := !\[([^\]]+)\]", block)[1])
        keep = [i for i in order if i != pivot]
        local_keep = re.search(rf"def reduced{a}Order [^\n]*?!\[([^\]]+)\]", text)[1]
        if [retained[int(i)] for i in local_keep.split(",")] != keep:
            raise ValueError(f"{name} edge {a}: reduced label mismatch")
        w = [weights[order.index(i)] for i in keep]
        B = [[A[i][j]-A[i][pivot]*A[pivot][j]/A[pivot][pivot] for j in keep] for i in keep]
        b = [r[i]-A[i][pivot]*r[pivot]/A[pivot][pivot] for i in keep]
        yield order, pivot, keep, A, r, B, b, w


def inspect(d):
    tables, margins, heights, attained = [], [], [], None
    for a, (_, pivot, keep, A, r, B, b, w) in enumerate(faces(d)):
        table = []
        for mask in range(1 << len(keep)):
            T = [i for i in range(len(keep)) if mask & (1 << i)]
            if set(range(len(keep)-1)) <= set(T):
                table.append("⟨false, fun _ => 0⟩")
                continue
            block = [[B[i][j] for j in T] for i in T]
            values = solve(block, [-b[i] for i in T])
            bad = next((i for i, v in zip(T, values) if v <= 0), None)
            rhs = [sum(w[i]*B[i][j] for i in range(len(w))) if bad is None
                   else Q(-int(j == bad)) for j in T]
            dual = dict(zip(T, solve(list(zip(*block)), rhs)))
            table.append("⟨" + str(bad is not None).lower() + "," +
                         lean_vec([dual.get(i, 0) for i in range(len(w))]) + "⟩")
            if bad is None:
                margin = sum(w[i]*(b[i]+sum(B[i][j]*v for j, v in zip(T, values))) for i in range(len(w)))
                margins.append(margin)
                heights.append(-(r[pivot]+sum(A[pivot][keep[j]]*v for j, v in zip(T, values)))/A[pivot][pivot])
                if margin == 1 and attained is None:
                    x = dict(zip(T, values))
                    attained = (a, [x.get(i, 0) for i in range(len(w))])
        tables.append(table)
    if min(margins) != 1 or attained is None:
        raise ValueError("Expected an attained unit invasion margin")
    return tables, attained, len(heights), sum(v < 0 for v in heights), min(heights)


def render(folder):
    records = models(folder)
    out = ["import Maths.LotkaVolterraRelayReduction.CatalogueLifts",
           "import Maths.LotkaVolterraRelayReduction.WeightMargin", "",
           "/-! Exact dual rows and equality witnesses. Generated by catalogue_weights.py. -/",
           "namespace Maths.LotkaVolterraRelayReduction.Catalogue", "open WeightMargin CertifiedCycle",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
           "def OriginalWeightsWork (d : CatalogueDeletion) (slot : Fin 5 → Fin 5) : Prop :=",
           "  (∀ a, Lower (d.reduced.face a).data (restricted d.source slot a)) ∧",
           "  (∃ a, Attained (d.reduced.face a).data (restricted d.source slot a)) ∧",
           "  (∀ a, restricted d.source slot a (d.reduced.face a).data.loser = 0 ∧",
           "    ∀ i ∈ (d.reduced.face a).data.target, 0 < restricted d.source slot a i)", ""]
    for idx, name in enumerate(SAMPLES):
        tables, (edge, x), feasible, neg, minimum = inspect(records[name])
        print(f"{name:>8}  feasible {feasible:2d}  negative {neg:2d}  min lift {str(minimum):>10}  min weighted invasion 1")
        out += [f"namespace Sample{name}", ""]
        for a, table in enumerate(tables):
            out += [f"private def marginRows{a} : Array (Row 4) := #[", "  " + ",\n  ".join(table) + "]", ""]
        out += ["private def marginRow (a : Fin 5) (T : Finset (Fin 4)) : Row 4 :=",
                "  ((![marginRows0,marginRows1,marginRows2,marginRows3,marginRows4] a)[supportMask T]?).getD ⟨false, fun _ => 0⟩", "",
                f"theorem original_weights_work : OriginalWeightsWork (catalogueModel {idx}) liftSlot := by",
                "  refine ⟨?_, ?_, by decide +kernel⟩", "  · intro a",
                "    apply lower_of_rows _ _ (marginRow a)", "    revert a; decide +kernel",
                f"  · exact ⟨{edge}, attained_of_witness _ _ {lean_vec(x)} (by decide +kernel)⟩", "",
                "theorem cycle_with_original_weights : reducedGeometry.Conclusion reducedCycle := by",
                "  apply Geometry.conclude_of_conditions reducedCycle_fits _ reducedGeometry_valid reducedCaps_strict reducedSeparated",
                "  intro a", "  refine ⟨WeightMargin.conditions _ (restricted sourceCycle liftSlot a) ?_",
                "    (original_weights_work.2.2 a).1 (original_weights_work.2.2 a).2 (original_weights_work.1 a), ?_, ?_⟩",
                "  all_goals revert a; decide +kernel", "", f"end Sample{name}", ""]
    out += ["/-- Original weights, common lower bound, attainment and the reduced attracting cycle. -/",
            "theorem seven_original_weights (i : Fin 7) :",
            "    OriginalWeightsWork (catalogueModel i) (catalogueSlots i) ∧",
            "    (catalogueModel i).after.Conclusion (catalogueModel i).reduced := by", "  fin_cases i"]
    out += [f"  · exact ⟨Sample{name}.original_weights_work, Sample{name}.cycle_with_original_weights⟩" for name in SAMPLES]
    return "\n".join(out + ["", "end Maths.LotkaVolterraRelayReduction.Catalogue", ""])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true", help="regenerate the Lean certificate tables")
    cli.add_argument("--catalogue", type=Path, default=ROOT / "research" / "six-species-classification")
    args = cli.parse_args()
    result = render(args.catalogue)
    target = MODULE / "CatalogueWeights.lean"
    if args.write:
        target.write_text(result, encoding="utf8", newline="\n")
    elif target.read_text(encoding="utf8") != result:
        raise SystemExit("Certificate tables differ; inspect the inputs before regenerating")
