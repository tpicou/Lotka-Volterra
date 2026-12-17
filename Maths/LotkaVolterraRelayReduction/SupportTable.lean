import Maths.LotkaVolterraRelayReduction.CatalogueWeights

/-! Certify the bookkeeping in Table 1. The solver that proposes a row does
not enter the proof. A feasible support has a rational witness and a forced
pivot height. An infeasible one has a forced nonpositive resident. -/
namespace Maths.LotkaVolterraRelayReduction.Catalogue.SupportTable
open CertifiedFace NonnegativeLift SchurFaceTransfer WeightMargin

abbrev Support := Finset (Fin 4)
structure Entry where
  idx : Fin 5
  row : Fin 5 → ℚ
  state : Fin 4 → ℚ

variable (D : Input (Fin 5)) (p : Fin 5) (F : Input (Fin 4)) (T : Support) (b : Entry)

def value : Option ℚ :=
  if b.idx = p then some (-D.intercept b.row) else none

def Checks : Prop :=
  (∀ i, i ∉ lift p T → b.row i = 0) ∧
  (∀ j ∈ lift p T, D.slope b.row j = if j = b.idx then 1 else 0) ∧
  if b.idx = p then
    (∀ j ∈ T, 0 < b.state j ∧ growthQ F b.state j = 0) ∧
    (∀ j ∉ T, b.state j = 0)
  else (∃ j ∈ T, b.idx = p.succAbove j) ∧ 0 ≤ D.intercept b.row

instance : Decidable (Checks D p F T b) := by unfold Checks; infer_instance

/-- An observable of all real solutions on a support, even without uniqueness. -/
theorem forced (matchFace : Matches D p F) (ok : Checks D p F T b)
    {x : Fin 4 → ℝ} (hx : OnSupport F T x) :
    point D p x b.idx = -(D.intercept b.row : ℝ) := by
  let y := point D p x
  have rate (j) : F.rate x j = (reduce D p F.loser).rate x j := by
    simp only [Input.rate, Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth,
      matchFace.2.2.1, matchFace.2.2.2]
  have resident (i) (hi : i ∈ lift p T) : D.rate y i = 0 := by
    by_cases e : i = p
    · subst i; exact pivot_rate D p matchFace.1 x
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    rw [show y = point D p x from rfl, keep_rate D p F.loser, ← rate]
    exact (hx.1 j ((keep_mem_lift p T j).mp hi)).2
  have outside (i) (hi : i ∉ lift p T) : y i = 0 := by
    have ne : i ≠ p := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq ne
    simpa [y] using hx.2 j (fun h => hi ((keep_mem_lift p T j).mpr h))
  have zero : (∑ i, (b.row i : ℝ) * D.rate y i) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    by_cases h : i ∈ lift p T
    · simp [resident i h]
    · simp [ok.1 i h]
  have term (j) : (D.slope b.row j : ℝ) * y j = if j = b.idx then y j else 0 := by
    by_cases h : j ∈ lift p T
    · rw [ok.2.1 j h]; split <;> simp
    · simp [outside j h]
  rw [D.weighted] at zero
  simp_rw [term] at zero
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at zero
  change y b.idx = _
  linarith

theorem reflects (matchFace : Matches D p F) (ok : Checks D p F T b) (h : ℝ) :
    (∃ x, OnSupport F T x ∧ height D p x = h) ↔
      ∃ q : ℚ, value D p b = some q ∧ (q : ℝ) = h := by
  have spec := ok.2.2
  by_cases e : b.idx = p
  · simp only [e, ite_true] at spec
    have fixed {x} (hx : OnSupport F T x) : height D p x = -(D.intercept b.row : ℝ) := by
      simpa only [e, point_pivot] using forced D p F T b matchFace ok hx
    have sol : OnSupport F T (fun i => (b.state i : ℝ)) := by
      refine ⟨fun i hi => ⟨Rat.cast_pos.mpr (spec.1 i hi).1, ?_⟩, fun i hi => ?_⟩
      · have eq := congrArg (fun v : ℚ => (v : ℝ)) (spec.1 i hi).2
        simpa [Input.rate, Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth,
          growthQ] using eq
      · simp [spec.2 i hi]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨-D.intercept b.row,by simp [value,e],by rw [Rat.cast_neg, fixed hx]⟩
    · rintro ⟨q,hq,rfl⟩
      simp only [value,e,ite_true,Option.some.injEq] at hq
      exact ⟨_, sol, by rw [← hq, Rat.cast_neg, fixed sol]⟩
  · simp only [e, ite_false] at spec
    obtain ⟨⟨j,hj,eq⟩,nonneg⟩ := spec
    constructor
    · rintro ⟨x,hx,_⟩
      have a := forced D p F T b matchFace ok hx
      rw [eq, point_keep] at a
      exact ((hx.1 j hj).1.not_ge (a.trans_le (neg_nonpos.mpr (by exact_mod_cast nonneg)))).elim
    · simp [value,e]

abbrev Data := Fin 5 → Support → Entry
def tests : Finset (Fin 5 × Support) :=
  Finset.univ.filter fun t => ¬ (Finset.univ.erase (3 : Fin 4)) ⊆ t.2

def result (i : Fin 7) (data : Data) (t : Fin 5 × Support) :=
  value ((catalogueModel i).source.face t.1).data (catalogueSlots i t.1) (data t.1 t.2)

def Valid (i : Fin 7) (data : Data) : Prop :=
  ∀ a, let D := ((catalogueModel i).source.face a).data
       let F := ((catalogueModel i).reduced.face a).data
       let p := catalogueSlots i a
       F.loser = 3 ∧ (D.A p p ≠ 0 ∧ (catalogueModel i).source.node a (catalogueModel i).pivot > 0) ∧
       ((catalogueModel i).source.face a).order p = (catalogueModel i).pivot ∧
       Matches D p F ∧ ∀ T, (a,T) ∈ tests → Checks D p F T (data a T)

instance (i : Fin 7) (data : Data) : Decidable (Valid i data) := by
  unfold Valid; infer_instance

theorem exact_entry (i : Fin 7) (data : Data) (ok : Valid i data)
    (a : Fin 5) (T : Support) (tested : (a,T) ∈ tests) (h : ℝ) :
    (∃ x, OnSupport ((catalogueModel i).reduced.face a).data T x ∧
       height ((catalogueModel i).source.face a).data (catalogueSlots i a) x = h) ↔
    ∃ q : ℚ, result i data (a,T) = some q ∧ (q : ℝ) = h :=
  reflects _ _ _ _ _ (ok a).2.2.2.1 ((ok a).2.2.2.2 T tested) h

def Summary (i : Fin 7) (data : Data) (pivot feasible negative : ℕ) (low : ℚ) : Prop :=
  (catalogueModel i).pivot.val + 1 = pivot ∧
  (tests.filter fun t => (result i data t).isSome).card = feasible ∧
  (tests.filter fun t => (result i data t).getD 0 < 0).card = negative ∧
  (∀ t ∈ tests, low ≤ (result i data t).getD low) ∧
  ∃ t ∈ tests, result i data t = some low

instance (i : Fin 7) (data : Data) (p f n : ℕ) (low : ℚ) :
    Decidable (Summary i data p f n low) := by unfold Summary; infer_instance

theorem test_count : tests.card = 70 ∧ 7 * tests.card = 490 := by decide +kernel

end Maths.LotkaVolterraRelayReduction.Catalogue.SupportTable
