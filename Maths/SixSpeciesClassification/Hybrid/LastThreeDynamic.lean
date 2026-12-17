import Maths.SixSpeciesClassification.Hybrid.LastThreeRows
import Maths.SixSpeciesClassification.Hybrid.MinorValues

/-! A test on distinguished species using the real determinants of the actual flow.
Only the strict version is needed when no zero-rate guard survives in a core. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Dynamic
open Maths.Counterexample
open MinorSigns (Five unitCode interactionCode appendColumn)
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
noncomputable section
set_option maxHeartbeats 5000000

def form (B : Interaction) (r : State) (H : Five) (d : ℝ) (j : Fin 13) : ℝ :=
  d * MinorSigns.value B r (appendColumn H j)

def score (B : Interaction) (r : State) (H : Five) (d : ℝ) (S : Face) : ℝ :=
  ∑ i, form B r H d (unitCode i) * rate B r S i

def strict (B : Interaction) (r : State) (w : Face → ℝ) (P : Face) : Prop :=
  ∃ S, 0 < w S ∧ (∃ i ∈ P, 0 < rate B r S i) ∧ ∀ i ∈ P, 0 ≤ rate B r S i

def loss (B : Interaction) (r : State) (w : Face → ℝ) (P S : Face) : Prop :=
  0 < w S ∧ ∃ i ∈ P, i ∉ S ∧ rate B r S i < 0

def positive (B : Interaction) (r : State) (w : Face → ℝ) (P : Face) (H : Five) (d : ℝ) : Prop :=
  strict B r w P ∨
    ∃ S, 0 < w S ∧
      (0 < form B r H d 12 ∨ ∃ j ∈ S, form B r H d (interactionCode j) < 0) ∧
      ∀ j ∈ S, form B r H d (interactionCode j) ≤ 0

def allowed (B : Interaction) (r : State) (w : Face → ℝ) (P : Face) (H : Five) (d : ℝ) : Prop :=
  ∃ T, loss B r w P T ∧ ∃ j ∈ T, 0 < form B r H d (interactionCode j)

theorem identity (B : Interaction) (r : State) (H : Five) (d : ℝ) (S : Face) :
    score B r H d S = form B r H d 12 +
      ∑ j, -form B r H d (interactionCode j) * formalFace B r S j := by
  let M := MinorSigns.matrix B r (appendColumn H 0)
  have units : WallMinors.weights M d = fun i => form B r H d (unitCode i) := by
    funext i
    rw [form,← MinorSigns.append_value,MinorSigns.source_unit]
    rfl
  have offset : LogWall.offset r (WallMinors.weights M d) = form B r H d 12 := by
    rw [WallMinors.offset_eq,form,← MinorSigns.append_value,MinorSigns.source_rhs]
  have col (j : Species) : LogWall.column B (WallMinors.weights M d) j =
      -form B r H d (interactionCode j) := by
    rw [WallMinors.column_eq,form,← MinorSigns.append_value,MinorSigns.source_interaction]
  have eq := LogWall.growth_identity B r (WallMinors.weights M d) (formalFace B r S)
  simp only [offset,col] at eq
  rw [units] at eq
  exact eq

variable {B : Interaction} {r : State} {w : Face → ℝ} {P : Face} {H : Five} {d : ℝ}

theorem vanishes (B : Interaction) (r : State) (H : Five) (d : ℝ) {i : Species}
    (rep : ∃ k, H k = unitCode i) : form B r H d (unitCode i) = 0 := by
  obtain ⟨k,hk⟩ := rep
  have same : appendColumn H (unitCode i) k.castSucc =
      appendColumn H (unitCode i) (Fin.last 5) := by
    simp only [appendColumn,Fin.lastCases_castSucc,Fin.lastCases_last,hk]
  rw [form,MinorSigns.repeated _ _ _ (Fin.castSucc_ne_last k) same,mul_zero]

theorem mean (law : WeightedFaces B r w)
    (nn : ∀ i, 0 ≤ form B r H d (unitCode i)) : (∑ S, w S * score B r H d S) ≤ 0 := by
  unfold score
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro i _
  refine le_of_eq_of_le ?_ (mul_nonpos_of_nonneg_of_nonpos (nn i) (law.mean i))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem resident_nonneg {S : Face} (phys : feasible B r S)
    (safe : ∀ j ∈ S, form B r H d (interactionCode j) ≤ 0) (j : Species) :
    0 ≤ -form B r H d (interactionCode j) * formalFace B r S j := by
  by_cases hj : j ∈ S
  · exact mul_nonneg (neg_nonneg.mpr (safe j hj)) (phys j hj).le
  rw [formalFace_absent B r S j hj,mul_zero]


theorem forces (law : WeightedFaces B r w) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (omitted : ∀ i, i ∉ P → ∃ j, H j = unitCode i)
    (onP : ∀ i ∈ P, 0 < form B r H d (unitCode i))
    (rhs : 0 ≤ form B r H d 12)
    (trigger : positive B r w P H d) : allowed B r w P H d := by
  have nn (i : Species) : 0 ≤ form B r H d (unitCode i) := by
    by_cases h : i ∈ P
    · exact (onP i h).le
    exact (vanishes B r H d (omitted i h)).ge
  have pos_score : ∃ S, 0 < w S ∧ 0 < score B r H d S := by
    rcases trigger with ⟨S,mass,⟨i,hi,hpos⟩,gains⟩ | ⟨S,mass,hpos,safe⟩
    · refine ⟨S,mass,Finset.sum_pos' ?_ ⟨i,Finset.mem_univ _,mul_pos (onP i hi) hpos⟩⟩
      intro j _
      by_cases hj : j ∈ P
      · exact mul_nonneg (nn j) (gains j hj)
      rw [vanishes B r H d (omitted j hj),zero_mul]
    · refine ⟨S,mass,?_⟩
      rw [identity]
      have phys := law.physical S mass
      rcases hpos with hr | ⟨j,hj,hneg⟩
      · exact add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun k _ => resident_nonneg phys safe k)
      exact add_pos_of_nonneg_of_pos rhs (Finset.sum_pos'
        (fun k _ => resident_nonneg phys safe k)
        ⟨j,Finset.mem_univ _,mul_pos (neg_pos.mpr hneg) (phys j hj)⟩)
  obtain ⟨S,mass,hstrict⟩ := pos_score
  obtain ⟨T,pos,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
    w (score B r H d) law.nn (mean law nn) S mass hstrict
  refine ⟨T,⟨pos,?_⟩,?_⟩
  · by_contra! bad
    apply neg.not_ge
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i ∈ P
    · apply mul_nonneg (nn i)
      by_cases ht : i ∈ T
      · exact (formalRate_resident_of_principal B r pp T i ht).ge
      exact bad i hi ht
    rw [vanishes B r H d (omitted i hi),zero_mul]
  · by_contra! safe
    rw [identity] at neg
    exact neg.not_ge (add_nonneg rhs (Finset.sum_nonneg fun j _ =>
      resident_nonneg (law.physical T pos) safe j))

open Lean Elab Command in
run_cmd do
  for decl in #[``identity, ``vanishes, ``mean, ``resident_nonneg, ``forces] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Dynamic
