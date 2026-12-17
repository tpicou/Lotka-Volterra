import Maths.SixSpeciesClassification.Hybrid.Pivot
import Maths.SixSpeciesClassification.AdmissiblePrincipal

/-! Formal faces and Cramer signs after normalization at a positive
equilibrium. All face equations are algebraic, including those with
zero or negative resident coordinates. The species speeds are retained
in the exact rate identity. -/
namespace Maths.SixSpeciesClassification.Hybrid
open Maths.Counterexample (Interaction State perCapita)
open PositiveEquilibriumNormalization
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_resident_of_principal
  formalFace_unique_of_principal)
open RelayChain.Obstructions (Admissible Embeds admissible_of_embedding)
noncomputable section

/-- The normalized coefficients inherit the principal-minor condition
because every signed edge is preserved. -/
theorem normalized_principal (B : Interaction) (q : State)
    (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn)) (hq : ∀ i, 0 < q i) :
    PrincipalGrowth.PrincipalPositive 6 (-(interaction B q)) := by
  have signs := interaction_signs B q hn hq
  have diag (i : Species) : interaction B q i i < 0 := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph (interaction B q) diag) (graph B hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.1.mp,(signs i j).1.mp⟩⟩
  exact principal_of_admissible diag (admissible_of_embedding sub ha)

variable (B : Interaction) (r q : State) (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, perCapita B r q i = 0)
include hn ha hq eq

/-- The same support labels both formal solutions, even on infeasible
faces. Dividing by the positive equilibrium preserves the absent zeros. -/
theorem normalized_face (S : Face) :
    coordinates q (formalFace B r S) =
      formalFace (interaction B q) (intrinsic B q) S := by
  apply formalFace_unique_of_principal (interaction B q) (intrinsic B q)
    (normalized_principal B q hn ha hq) S
  · intro i hi
    exact (coordinates_zero_iff q (formalFace B r S) hq i).mpr
      (formalFace_absent B r S i hi)
  · intro i hi
    rw [← normalized_growth_affine B q (coordinates q (formalFace B r S)) i]
    exact (growth_zero_iff B r q (formalFace B r S) hn hq eq i).mp
      (formalFace_resident_of_principal B r (principal_of_admissible hn ha) S i hi)

theorem normalized_feasible (S : Face) :
    feasible B r S ↔ feasible (interaction B q) (intrinsic B q) S := by
  unfold feasible
  rw [← normalized_face B r q hn ha hq eq S]
  exact forall_congr' fun i => forall_congr' fun _ =>
    (coordinates_positive_iff q (formalFace B r S) hq i).symm

/-- Each original growth rate is the corresponding normalized rate
multiplied by its own strictly positive row speed. -/
theorem normalized_rate (S : Face) (i : Species) :
    rate B r S i =
      speed B q i * rate (interaction B q) (intrinsic B q) S i := by
  have identity := growth_normalization B r q (formalFace B r S) hn hq eq i
  rw [normalized_growth_affine, normalized_face B r q hn ha hq eq S] at identity
  exact identity

/-- The positive test is unchanged for every outsider on every face. -/
theorem normalized_sign (S : Face) (i : Species) (hi : i ∉ S) :
    0 < numerator B r S i ↔ 0 < numerator (interaction B q) (intrinsic B q) S i := by
  rw [← rate_pos_iff_numerator B r (principal_of_admissible hn ha) S i hi,
    ← rate_pos_iff_numerator (interaction B q) (intrinsic B q)
      (normalized_principal B q hn ha hq) S i hi,
    normalized_rate B r q hn ha hq eq S i]
  exact mul_pos_iff_of_pos_left (speed_positive B q hn hq i)

theorem normalized_negative (S : Face) (i : Species) (hi : i ∉ S) :
    numerator B r S i < 0 ↔ numerator (interaction B q) (intrinsic B q) S i < 0 := by
  rw [← rate_neg_iff_numerator B r (principal_of_admissible hn ha) S i hi,
    ← rate_neg_iff_numerator (interaction B q) (intrinsic B q)
      (normalized_principal B q hn ha hq) S i hi,
    normalized_rate B r q hn ha hq eq S i]
  have pos := speed_positive B q hn hq i
  exact ⟨fun h => lt_of_not_ge fun ge => (not_lt_of_ge (mul_nonneg pos.le ge)) h,
    fun h => mul_neg_of_pos_of_neg pos h⟩

theorem normalized_zero (S : Face) (i : Species) (hi : i ∉ S) :
    numerator B r S i = 0 ↔ numerator (interaction B q) (intrinsic B q) S i = 0 := by
  rw [← rate_zero_iff_numerator B r (principal_of_admissible hn ha) S i hi,
    ← rate_zero_iff_numerator (interaction B q) (intrinsic B q)
      (normalized_principal B q hn ha hq) S i hi,
    normalized_rate B r q hn ha hq eq S i]
  simp [(speed_positive B q hn hq i).ne']

end

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``normalized_principal, ``normalized_face, ``normalized_feasible,
      ``normalized_rate, ``normalized_sign, ``normalized_negative, ``normalized_zero] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid
