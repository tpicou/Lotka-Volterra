import Maths.SixSpeciesClassification.Hybrid.CoverageRows

/-! A short witness for each impossible interval. Only a single incoming
cut, a single failing simple cycle, or a single signed placement is tested.
The signs in a seed are taken from the locked catalogue itself. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Reject

open All (rows row_count)

def Rejected (r : Interval) : Prop := ∀ b, Candidate b → ¬ Fits r b

theorem valid_of_rejected {r : Interval} (bad : Rejected r) : ValidRow r :=
  fun b hb fit => (bad b hb fit).elim

private def closed (hi : ℕ) (S : Finset Vertex) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ ∀ i ∈ S, ∀ j ∉ S, bits hi (slot j i) = false

private instance (hi : ℕ) (S : Finset Vertex) : Decidable (closed hi S) := by
  unfold closed
  infer_instance

private theorem of_cut (r : Interval) (S : Finset Vertex) (h : closed r.2 S) : Rejected r := by
  intro b hb fit
  obtain ⟨i,inside,j,outside,hit⟩ := connected_mono fit.2 hb.1 S h.1 h.2.1
  exact Bool.false_ne_true ((h.2.2 i inside j outside).symm.trans hit)

private def badCycle (b : Bits) (d : ℕ) (v : Fin (d+1) → Vertex) : Prop :=
  Function.Injective v ∧
  (∀ i, v i ≠ v (finRotate _ i) ∧ input b (v (finRotate _ i)) (v i) ≠ 0) ∧
  ¬ ∃! i, input b (v (finRotate _ i)) (v i) < 0

private instance (b : Bits) (d : ℕ) (v : Fin (d+1) → Vertex) :
    Decidable (badCycle b d v) := by
  unfold badCycle ExistsUnique
  infer_instance

private theorem of_cycle (r : Interval) (d : ℕ) (v : Fin (d+1) → Vertex)
    (h : badCycle (bits r.1) d v) : Rejected r := by
  intro b hb fit
  have c := criterion_of_embedding (graph_mono fit.1) ((accepts_iff b).mp hb.2.2)
  have orbit (i j : Fin (d+1)) : ∃ n : ℕ, (finRotate _)^[n] i = j := by
    refine ⟨(j-i).val,?_⟩
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    abel
  have edges (i) : v i ≠ v (finRotate _ i) ∧
      matrix (bits r.1) (v (finRotate _ i)) (v i) ≠ 0 :=
    ⟨(h.2.1 i).1,by unfold matrix; exact_mod_cast (h.2.1 i).2⟩
  have neg (i) : matrix (bits r.1) (v (finRotate _ i)) (v i) < 0 ↔
      input (bits r.1) (v (finRotate _ i)) (v i) < 0 := Int.cast_lt_zero
  obtain ⟨i,hi,unique⟩ := c.1 ⟨v,h.1⟩ (finRotate _) orbit edges
  exact h.2.2 ⟨i,(neg i).mp hi,fun j hj => unique j ((neg j).mpr hj)⟩

private def seed (a : Fin 49) : Seed :=
  catalogue[a.val]'(by simpa only [catalogue_checked.1] using a.isLt)

private def placed (b : Bits) (s : Seed) (f : Fin s.rows.length → Vertex) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin s.rows.length, i ≠ j →
    (0 < s.integerEntry i j → 0 < input b (f i) (f j)) ∧
    (s.integerEntry i j < 0 → input b (f i) (f j) < 0)

private instance (b : Bits) (s : Seed) (f : Fin s.rows.length → Vertex) :
    Decidable (placed b s f) := by
  unfold placed
  infer_instance

private theorem of_seed (r : Interval) (a : Fin 49) (f : Fin (seed a).rows.length → Vertex)
    (h : placed (bits r.1) (seed a) f) : Rejected r := by
  intro b hb fit
  have c := criterion_of_embedding (graph_mono fit.1) ((accepts_iff b).mp hb.2.2)
  apply c.2 (seed a) (List.getElem_mem ..)
  refine ⟨⟨f,h.1⟩,?_⟩
  intro i j ne
  erw [matrix_eq_code (seed a) i j]
  change (0 < ((seed a).integerEntry i j : ℝ) → 0 < (input (bits r.1) (f i) (f j) : ℝ)) ∧
    (((seed a).integerEntry i j : ℝ) < 0 → (input (bits r.1) (f i) (f j) : ℝ) < 0)
  rw [Int.cast_pos,Int.cast_pos,Int.cast_lt_zero,Int.cast_lt_zero]
  exact h.2 i j ne

private def vertex (w i : ℕ) : Vertex := Fin.ofNat 6 (w / 64 / 8^i % 8)
private def subset (w : ℕ) := Finset.univ.filter fun i : Vertex => w.testBit i.val

/-- The small fields of a code are untrusted. Every decoded function is
checked for injectivity on the actual domain of its cycle or seed. -/
def check (i : ℕ) (r : Interval) (w : ℕ) : Bool :=
  if i < 62 then decide (closed r.2 (subset w))
  else if i < 414 then decide (badCycle (bits r.1) (w%64) (fun j => vertex w j.val))
  else decide (placed (bits r.1) (seed (Fin.ofNat 49 (w%64))) (fun j => vertex w j.val))

theorem checked (i : ℕ) (r : Interval) (w : ℕ) (ok : check i r w = true) : Rejected r := by
  unfold check at ok
  split_ifs at ok
  · exact of_cut r (subset w) (of_decide_eq_true ok)
  · exact of_cycle r (w%64) (fun j => vertex w j.val) (of_decide_eq_true ok)
  · exact of_seed r (Fin.ofNat 49 (w%64)) (fun j => vertex w j.val) (of_decide_eq_true ok)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Lean Elab Term in
elab "orderedReject% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected rejection witnesses"
  let lines := ((raw.replace "\r" "").trimAscii.toString.splitOn "\n")
  let codes ← lines.mapM fun line => do
    let some n := line.toNat? | throwError "invalid code {line}"
    return n
  return mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Nat) (toExpr codes)

def codes : Array ℕ := orderedReject%
  (include_str "../../../research/six-species-classification/ordered-coverage/coverage.reject")

private def pass (i : ℕ) : Bool := check i (row rows i) (codes[i]?.getD 0)

private theorem cuts : ∀ i : Fin 62, pass i.val = true := by decide +kernel
private theorem cycles : ∀ i : Fin 352, pass (i.val+62) = true := by decide +kernel
private theorem seeds : ∀ i : Fin 532, pass (i.val+414) = true := by decide +kernel

/-- All 946 graph-only exclusions. These rows require no permanence theorem. -/
theorem rejected (i : ℕ) (hi : i < 946) : Rejected (row rows i) := by
  apply checked i _ (codes[i]?.getD 0)
  change pass i = true
  by_cases cut : i < 62
  · exact cuts ⟨i,cut⟩
  by_cases cycle : i < 414
  · have h : pass (i-62+62) = true := cycles ⟨i-62,by omega⟩
    rwa [Nat.sub_add_cancel (by omega : 62 ≤ i)] at h
  have h : pass (i-414+414) = true := seeds ⟨i-414,by omega⟩
  rwa [Nat.sub_add_cancel (by omega : 414 ≤ i)] at h

theorem positive_rows (cover : Exhaustive rows) (b : Bits) (hb : Candidate b) :
    ∃ i : ℕ, 946 ≤ i ∧ i < 8481 ∧ Fits (row rows i) b := by
  obtain ⟨i,hi,fit⟩ := cover b
  rw [row_count] at hi
  exact ⟨i,le_of_not_gt (fun h => rejected i h b hb fit),hi,fit⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``checked,``rejected,``positive_rows] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Reject
