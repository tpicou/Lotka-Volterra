import Maths.LotkaVolterraSurvivingWeights.BoundaryWeightSearch
import Maths.LotkaVolterraSurvivingWeights.JansenPermanence
import Maths.LotkaVolterraRelayReduction.CatalogueInput

/-! Synthesis for each scalar Schur deletion and for the original model. -/
namespace Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch
open RationalConeSearch SchurWeights
open Filter
variable {n : ℕ}

def signCuts (U : Finset (Fin n)) : List (Cut n) :=
  (List.finRange n).map (fun i => if i ∈ U then ⟨axis i,true⟩ else ⟨-(axis i),false⟩)

/-- Exactly the target species receive strictly positive weights. -/
def Signs (U : Finset (Fin n)) (w : Space n) := (∀ i ∈ U, 0 < w i) ∧ ∀ i ∉ U, w i = 0

private theorem sign_iff (U : Finset (Fin n)) (w : Space n) :
    Fits (signCuts U) w ↔ Signs U w := by
  have neg (i : Fin n) : form (-(axis i)) w = -w i := by
    simp only [form_apply,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]
    rw [← form_apply,Model.form_axis]
  constructor
  · rintro ⟨hn,holds⟩
    have each (i : Fin n) := holds _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · simpa only [hi,ite_true,Cut.holds,Model.form_axis] using each i
    · exact le_antisymm (by simpa only [hi,ite_false,Cut.holds,Bool.false_eq_true,neg,neg_nonneg] using each i) (hn i)
  · rintro ⟨pos,z⟩
    refine ⟨fun i => ?_,fun c hc => ?_⟩
    · by_cases h : i ∈ U
      · exact (pos i h).le
      · exact (z i h).ge
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      by_cases h : i ∈ U
      · simpa only [h,ite_true,Cut.holds,Model.form_axis] using pos i h
      · simp only [h,ite_false,Cut.holds,Bool.false_eq_true,neg,neg_nonneg]
        exact (z i h).le

namespace Model
def reduce (M : Model (n+1)) (p : Fin (n+1)) : Model n :=
  ⟨Catalogue.schurA M.A p p.succAbove, Catalogue.schurR M.A M.r p p.succAbove⟩

def retained (U : Finset (Fin (n+1))) (p : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => p.succAbove i ∈ U)

def extend (p : Fin (n+1)) (c : Cut n) : Cut (n+1) := ⟨p.insertNth 0 c.row,c.strict⟩

private theorem extend_iff (p : Fin (n+1)) (c : Cut n) (w : Space (n+1)) :
    (extend p c).holds w ↔ c.holds (w ∘ p.succAbove) := by
  have eq : form (p.insertNth 0 c.row) w = form c.row (w ∘ p.succAbove) := by
    rw [form_apply,Fin.sum_univ_succAbove _ p,form_apply]
    simp
  simp only [extend,Cut.holds,eq]

def originalCuts (M : Model n) (U : Finset (Fin n)) := signCuts U ++ M.cuts U
def original (M : Model n) (U : Finset (Fin n)) := solve (M.originalCuts U)

theorem original_iff (M : Model n) (U : Finset (Fin n)) (w : Space n) :
    Fits (M.originalCuts U) w ↔ Signs U w ∧ Certificate M.growth U w := by
  simp only [originalCuts,Fits,List.mem_append,or_imp,forall_and]
  rw [← and_assoc, ← M.cuts_iff]
  exact and_congr (sign_iff _ _) Iff.rfl

theorem original_sound (M : Model n) (U : Finset (Fin n)) {q : Vec n}
    (out : M.original U = some q) : Signs U (cast q) ∧ Certificate M.growth U (cast q) :=
  (M.original_iff U _).1 (solve_sound _ out)

theorem original_none_iff (M : Model n) (U : Finset (Fin n)) :
    M.original U = none ↔ ¬ ∃ w : Space n, Signs U w ∧ Certificate M.growth U w := by
  rw [original, solve_none_iff]
  simp only [M.original_iff]

/-- No deletion: synthesis supplies Jansen's weights from the rational model. -/
theorem original_permanence [Nonempty (Fin n)] (M : Model n) {q : Vec n}
    (out : M.original Finset.univ = some q)
    (global : ∀ y : Space n, (∀ i, 0 ≤ y i) → ∃ x,
      JansenPermanence.Trajectory (fun i j => (M.A i j : ℝ)) (cast M.r) x ∧ x 0 = y)
    (B : ℝ) (hB : 0 ≤ B) (bounded : ∀ x, JansenPermanence.Trajectory
      (fun i j => (M.A i j : ℝ)) (cast M.r) x → (∀ i, 0 ≤ x 0 i) →
      ∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ B) :
    ∃ C : Set (Space n), IsCompact C ∧ C ⊆ {y | ∀ i, 0 < y i} ∧
      (∀ y : Space n, (∀ i, 0 < y i) → ∃ x, JansenPermanence.Trajectory
        (fun i j => (M.A i j : ℝ)) (cast M.r) x ∧ x 0 = y ∧ ∀ᶠ t : ℝ in atTop, x t ∈ C) ∧
      ∀ x, JansenPermanence.Trajectory (fun i j => (M.A i j : ℝ)) (cast M.r) x →
        (∀ i, 0 < x 0 i) → ∀ᶠ t : ℝ in atTop, x t ∈ C := by
  obtain ⟨sg,cert⟩ := M.original_sound _ out
  apply JansenPermanence.jansen _ _ (cast q) (fun i => (sg.1 i (Finset.mem_univ _)).le) _ global B hB bounded
  intro x hn miss eq
  obtain ⟨i,hi⟩ := miss
  exact cert x hn ⟨i,Finset.mem_univ _,hi⟩ eq

def Common (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) (w : Space (n+1)) :=
  Signs U w ∧ Certificate M.growth U w ∧
    Certificate (M.reduce p).growth (retained U p) (w ∘ p.succAbove)

def jointCuts (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) :=
  M.originalCuts U ++ ((M.reduce p).cuts (retained U p)).map (extend p)

theorem joint_iff (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) (w : Space (n+1)) :
    Fits (M.jointCuts U p) w ↔ M.Common U p w := by
  have split : Fits (M.jointCuts U p) w ↔ Fits (M.originalCuts U) w ∧
      ∀ c ∈ (M.reduce p).cuts (retained U p), c.holds (w ∘ p.succAbove) := by
    simp only [jointCuts,Fits,List.mem_append,or_imp,forall_and,List.mem_map,
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,extend_iff,and_assoc]
  rw [split, M.original_iff, (M.reduce p).cuts_iff, Common, and_assoc]

inductive Verdict (d : ℕ) where
  | zeroPivot
  | impossible
  | found (weights : Vec d)
deriving DecidableEq

def search (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) : Verdict (n+1) :=
  if M.A p p = 0 then .zeroPivot else
    match solve (M.jointCuts U p) with
    | none => .impossible
    | some q => .found q

def searchAll (M : Model (n+1)) (U : Finset (Fin (n+1))) :=
  (List.finRange (n+1)).map (fun p => (p,M.search U p))

theorem all_candidates (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) :
    (p,M.search U p) ∈ M.searchAll U := List.mem_map.mpr ⟨p,List.mem_finRange p,rfl⟩

@[simp] theorem zeroPivot_iff (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) :
    M.search U p = .zeroPivot ↔ M.A p p = 0 := by
  unfold search
  split
  · simp_all
  · cases solve (M.jointCuts U p) <;> simp_all

theorem found_sound (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) {q : Vec (n+1)}
    (out : M.search U p = .found q) : M.A p p ≠ 0 ∧ M.Common U p (cast q) := by
  unfold search at out
  split at out
  · contradiction
  · rename_i hd
    split at out
    · contradiction
    · rename_i v hv
      cases out
      exact ⟨hd,(M.joint_iff _ _ _).1 (solve_sound _ hv)⟩

/-- A negative answer excludes every real common persistence weight vector. -/
theorem impossible_iff (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) :
    M.search U p = .impossible ↔ M.A p p ≠ 0 ∧ ¬ ∃ w : Space (n+1), M.Common U p w := by
  by_cases hd : M.A p p = 0
  · simp [search,hd]
  · have iff := solve_none_iff (M.jointCuts U p)
    simp only [M.joint_iff] at iff
    cases h : solve (M.jointCuts U p) <;> simp_all [search]

theorem found_iff (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) :
    (∃ q, M.search U p = .found q) ↔ M.A p p ≠ 0 ∧ ∃ w : Space (n+1), M.Common U p w := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨hd,cert⟩ := M.found_sound U p h
    exact ⟨hd,_,cert⟩
  · rintro ⟨hd,h⟩
    cases out : M.search U p with
    | zeroPivot => exact (hd ((M.zeroPivot_iff U p).mp out)).elim
    | impossible => exact (((M.impossible_iff U p).mp out).2 h).elim
    | found q => exact ⟨q,rfl⟩

/-- A selected deletion yields uniform persistence of the retained targets
on classical reduced trajectories with the indicated common upper bound. -/
theorem found_persistence (M : Model (n+1)) (U : Finset (Fin (n+1))) (p : Fin (n+1)) {q : Vec (n+1)}
    (out : M.search U p = .found q) (nonempty : (retained U p).Nonempty) (M₀ : ℝ) (bound : 0 ≤ M₀) :
    ∃ d > (0 : ℝ), ∀ x, JansenPermanence.Trajectory (fun i j => ((M.reduce p).A i j : ℝ))
      (cast (M.reduce p).r) x → (∀ i, 0 ≤ x 0 i) → (∀ i ∈ retained U p, 0 < x 0 i) →
      (∀ᶠ t : ℝ in atTop, ∀ i, x t i ≤ M₀) →
      ∀ᶠ t : ℝ in atTop, ∀ i ∈ retained U p, d ≤ x t i ∧ x t i ≤ M₀ := by
  obtain ⟨_,sg,_,cert⟩ := M.found_sound U p out
  have member (i : Fin n) : i ∈ retained U p ↔ p.succAbove i ∈ U := by simp [retained]
  apply JansenPermanence.bounded_tails _ _ _ bound _ nonempty
    (fun i => cast q (p.succAbove i)) (fun i => sg.1 _ ((member _).1 i.property))
  exact JansenPermanence.faceWeights_of_certificate _ _ _ (cast q ∘ p.succAbove)
    (fun i hi => sg.2 _ (fun h => hi ((member _).2 h))) cert

end Model
end Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch
