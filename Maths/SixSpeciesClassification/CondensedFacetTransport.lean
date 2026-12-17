import Maths.SixSpeciesClassification.AdmissiblePrincipal
import Maths.SixSpeciesClassification.CondensedFacetRules
import Maths.SixSpeciesClassification.GraphDecision

/-! Connect the finite sign and order checks to each realization in the
original time and population coordinates. Only formal equilibrium data
are normalized, never the trajectories. -/
namespace Maths.SixSpeciesClassification.CondensedFacetTransport
open Maths.Counterexample FamilyFaceGeometry ProfileAFormalFaces ProfileAUVWMixtures
open CondensedFacetRules
open RelayChain.Obstructions (Admissible)
noncomputable section

def Realizes (arcs neg : Nat) (B : Interaction) : Prop :=
  ∀ i j, ProfileACanonical.RealizesSign (pattern arcs neg i j) (B i j)

def signed (arcs neg : Nat) : GraphDecision.Input := fun i j =>
  if pattern arcs neg i j = 2 then -1 else if pattern arcs neg i j = 1 then 1 else 0

theorem diagonal {arcs neg : Nat} {B : Interaction} (h : Realizes arcs neg B) (i : Fin 6) :
    B i i < 0 := (h i i).2.2 (by simp [pattern])

theorem admissible {arcs neg : Nat} {B : Interaction} (h : Realizes arcs neg B)
    (test : GraphDecision.cycleAccepts (signed arcs neg) = true) :
    Admissible (graph B (diagonal h)) := by
  refine (GraphDecision.cycleAccepts_iff _ B (diagonal h) ?_).mp test
  intro i j
  have spec := ProfileACanonical.realizesSign_exact _ _ (h i j)
  rw [spec.2.2,spec.2.1]
  simp only [signed]
  generalize pattern arcs neg i j = k
  fin_cases k <;> norm_num

structure Normalized where
  mat : Interaction

instance : Family Normalized where
  matrix p := p.mat
  Good p := PrincipalGrowth.PrincipalPositive 6 (-p.mat)
  principal _ h := h

private def params (B : Interaction) (q : State) : Normalized :=
  ⟨PositiveEquilibriumNormalization.interaction B q⟩

variable {arcs neg : Nat} {B : Interaction} (h : Realizes arcs neg B)
    (r q : State) (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)

include h hq in
private theorem normalizedSigns : Realizes arcs neg (matrix (params B q)) := by
  intro i j
  have hs := PositiveEquilibriumNormalization.interaction_signs B q (diagonal h) hq i j
  exact ⟨fun z => hs.2.2.mpr ((h i j).1 z),fun pos => hs.2.1.mpr ((h i j).2.1 pos),
    fun neg => hs.1.mpr ((h i j).2.2 neg)⟩

include h hq eq in
private theorem transport (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (good : Good (params B q)) : FamilyFacePlacement.Transport B r (params B q) := by
  let p := params B q
  have rates (x : State) (i : Fin 6) : perCapita B r x i =
      PositiveEquilibriumNormalization.speed B q i *
        perCapita (matrix p) (intrinsic p) (PositiveEquilibriumNormalization.coordinates q x) i := by
    rw [← PositiveEquilibriumNormalization.growth_fin_six,
      PositiveEquilibriumNormalization.growth_normalization B r q x (diagonal h) hq eq i,
      PositiveEquilibriumNormalization.normalized_growth_affine]
    rfl
  have speed := PositiveEquilibriumNormalization.speed_positive B q (diagonal h) hq
  have faces (s : Mask) : PositiveEquilibriumNormalization.coordinates q (formalFace B r (cell s)) =
      formalFace (matrix p) (intrinsic p) (cell s) := by
    apply formalFace_unique_of_principal _ _ (FamilyFaceGeometry.principal p good)
    · intro i hi
      exact (PositiveEquilibriumNormalization.coordinates_zero_iff _ _ hq _).mpr
        (formalFace_absent _ _ _ i hi)
    · intro i hi
      have z := formalFace_resident_of_principal B r principal _ i hi
      change perCapita B r _ i = 0 at z
      rw [rates] at z
      exact (mul_eq_zero.mp z).resolve_left (speed i).ne'
  have signs (s : Mask) (i : Fin 6) :
      (0 < formalRate B r (cell s) i ↔ 0 < rate p s i) ∧
      (formalRate B r (cell s) i < 0 ↔ rate p s i < 0) := by
    have scaled : formalRate B r (cell s) i = PositiveEquilibriumNormalization.speed B q i *
        rate p s i := by
      change perCapita B r _ _ = _
      rw [rates,faces,← rate_eq p good]
      rfl
    rw [scaled]
    simp [speed i,mul_neg_iff,not_lt_of_ge (speed i).le]
  have missing (s : Mask) (i) (absent : resident s i = false) :
      (0 < formalRate B r (cell s) i ↔ 0 < coordAt p s i) ∧
      (formalRate B r (cell s) i < 0 ↔ coordAt p s i < 0) := by
    simpa [rate,absent] using signs s i
  refine ⟨?_,missing,?_,?_⟩
  · intro s phys i hi
    have pop := population_eq p good s i
    simp only [hi,ite_true] at pop
    change 0 < coordAt p s i
    rw [← pop]
    change 0 < formalFace (matrix p) (intrinsic p) (cell s) i
    rw [← faces]
    exact (PositiveEquilibriumNormalization.coordinates_positive_iff _ _ hq _).mpr
      (phys i ((cell_mem ..).mpr hi))
  · intro s i loss
    have hs := (signs s i).2.mp loss
    cases hz : resident s i <;> simp [rate,hz] at hs ⊢
    exact hs
  · rintro s t ⟨ne,gained,lost⟩
    refine ⟨fun same => ne (same ▸ rfl),?_,?_⟩
    · intro i ht hs
      have pos := gained _ ((cell_mem ..).mpr ht) (fun mem => by simpa [hs] using (cell_mem _ _).mp mem)
      exact le_of_not_gt (fun loss => pos.not_gt ((missing s i hs).2.mpr loss))
    · intro i hs ht
      have neg := lost _ ((cell_mem ..).mpr hs) (fun mem => by simpa [ht] using (cell_mem _ _).mp mem)
      exact le_of_not_gt (fun gain => neg.not_gt ((missing t i ht).1.mpr gain))

include h hq eq in
theorem facet_sinks (test : GraphDecision.cycleAccepts (signed arcs neg) = true)
    (refuted : ∀ v, ¬ Valid arcs neg v) : ProfileAProperGraphCommon.FacetSinks B r := by
  have principal := principal_of_admissible (diagonal h) (admissible h test)
  have signs := normalizedSigns h q hq
  have good : Good (params B q) := principal_of_admissible (diagonal signs) (admissible signs test)
  apply FamilyFacePlacement.sinks (cells := []) (transport h r q hq eq principal good)
  exact fun w scenario => refuted _ (valid arcs neg _ good signs w scenario)

end
end Maths.SixSpeciesClassification.CondensedFacetTransport
