import Maths.SixSpeciesClassification.ProfileACanonical
import Maths.SixSpeciesClassification.PositiveEquilibriumNormalization

/-! Arbitrary real realizations of the profile A sign key are represented by
the positive twelve-parameter family after positive-equilibrium normalization.
The species-dependent speeds are retained in all actual growth identities. -/
namespace Maths.SixSpeciesClassification.ProfileARealization
open ProfileAExclusion ProfileACanonical
open PositiveEquilibriumNormalization
noncomputable section

abbrev Interaction := Fin 6 → Fin 6 → ℝ
abbrev State := Fin 6 → ℝ

def RealizesCanonical (B : Interaction) : Prop :=
  ∀ i j, RealizesSign (canonicalPattern i j) (B i j)

def pullMatrix (B : Interaction) : Interaction := fun i j => B (sigma i) (sigma j)

def displayedParameters (D : Interaction) : Parameters where
  a := D 0 1
  b := -D 0 4
  c := D 0 5
  d := -D 1 0
  e := D 1 2
  f := -D 2 3
  g := D 2 5
  h := D 3 2
  i := D 3 4
  j := D 4 0
  k := -D 5 0
  l := -D 5 3

def extractedParameters (B : Interaction) : Parameters := displayedParameters (pullMatrix B)

theorem pulled_signs (B : Interaction) (hB : RealizesCanonical B) (i j : Fin 6) :
    RealizesSign (displayedPattern i j) (pullMatrix B i j) := by
  rw [literal_pattern_binding]
  exact hB (sigma i) (sigma j)

theorem displayed_parameters_positive (D : Interaction)
    (hD : ∀ i j, RealizesSign (displayedPattern i j) (D i j)) :
    Positive (displayedParameters D) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hD 0 1).2.1 (by decide)
  · exact neg_pos.mpr ((hD 0 4).2.2 (by decide))
  · exact (hD 0 5).2.1 (by decide)
  · exact neg_pos.mpr ((hD 1 0).2.2 (by decide))
  · exact (hD 1 2).2.1 (by decide)
  · exact neg_pos.mpr ((hD 2 3).2.2 (by decide))
  · exact (hD 2 5).2.1 (by decide)
  · exact (hD 3 2).2.1 (by decide)
  · exact (hD 3 4).2.1 (by decide)
  · exact (hD 4 0).2.1 (by decide)
  · exact neg_pos.mpr ((hD 5 0).2.2 (by decide))
  · exact neg_pos.mpr ((hD 5 3).2.2 (by decide))

theorem displayed_matrix_reconstruction (D : Interaction)
    (hdiag : ∀ i, D i i = -1)
    (hD : ∀ i j, RealizesSign (displayedPattern i j) (D i j)) :
    ProfileAMatrix.matrix (displayedParameters D) = D := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [ProfileAMatrix.matrix,displayedParameters]
  all_goals first
  | exact (hdiag _).symm
  | exact ((hD _ _).1 (by decide)).symm

theorem extracted_parameters_positive (B : Interaction) (hB : RealizesCanonical B) :
    Positive (extractedParameters B) :=
  displayed_parameters_positive (pullMatrix B) (pulled_signs B hB)

/-- The converse parametrization includes every real normalized realization,
not only matrices already presented by the twelve coefficient names. -/
theorem normalized_parametrization (B : Interaction)
    (hdiag : ∀ i, B i i = -1) (hB : RealizesCanonical B) :
    Positive (extractedParameters B) ∧ canonicalMatrix (extractedParameters B) = B := by
  refine ⟨extracted_parameters_positive B hB, ?_⟩
  have hd := displayed_matrix_reconstruction (pullMatrix B)
    (fun i => hdiag (sigma i)) (pulled_signs B hB)
  funext i j
  have h := congrFun (congrFun hd (sigma.symm i)) (sigma.symm j)
  simpa only [canonicalMatrix, extractedParameters, pullMatrix,
    sigma.apply_symm_apply] using h

theorem diagonal_negative (B : Interaction) (hB : RealizesCanonical B) (i : Fin 6) :
    B i i < 0 := (hB i i).2.2 (by simp [canonicalPattern])

def normalizedParameters (B : Interaction) (q : State) : Parameters :=
  extractedParameters (PositiveEquilibriumNormalization.interaction B q)

theorem normalized_signs (B : Interaction) (q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i) :
    RealizesCanonical (PositiveEquilibriumNormalization.interaction B q) := by
  intro i j
  have hs := PositiveEquilibriumNormalization.interaction_signs B q (diagonal_negative B hB) hq i j
  exact ⟨fun h => hs.2.2.mpr ((hB i j).1 h),
    fun h => hs.2.1.mpr ((hB i j).2.1 h),
    fun h => hs.1.mpr ((hB i j).2.2 h)⟩

theorem normalized_representation (B : Interaction) (q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i) :
    Positive (normalizedParameters B q) ∧
      canonicalMatrix (normalizedParameters B q) = PositiveEquilibriumNormalization.interaction B q :=
  normalized_parametrization (PositiveEquilibriumNormalization.interaction B q)
    (PositiveEquilibriumNormalization.diagonal_minus_one B q (diagonal_negative B hB) hq) (normalized_signs B q hB hq)

theorem normalized_intrinsic_identity (B : Interaction) (q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i) :
    canonicalIntrinsic (normalizedParameters B q) = PositiveEquilibriumNormalization.intrinsic B q := by
  funext i
  simp only [canonicalIntrinsic, PositiveEquilibriumNormalization.intrinsic, (normalized_representation B q hB hq).2]

theorem normalized_growth_identity (B : Interaction) (q u : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i) (i : Fin 6) :
    canonicalGrowth (normalizedParameters B q) u i = PositiveEquilibriumNormalization.normalizedGrowth B q u i := by
  rw [PositiveEquilibriumNormalization.normalized_growth_affine]
  simp only [canonicalGrowth, PositiveEquilibriumNormalization.growth, normalized_intrinsic_identity B q hB hq,
    (normalized_representation B q hB hq).2]

/-- The actual per-capita law of every compatible original matrix is the
canonical profile law in positive-equilibrium coordinates, with its speed. -/
theorem original_growth_identity (B : Interaction) (r q x : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, PositiveEquilibriumNormalization.growth B r q i = 0) (i : Fin 6) :
    PositiveEquilibriumNormalization.growth B r x i = PositiveEquilibriumNormalization.speed B q i *
      canonicalGrowth (normalizedParameters B q) (PositiveEquilibriumNormalization.coordinates q x) i := by
  rw [normalized_growth_identity B q _ hB hq]
  exact PositiveEquilibriumNormalization.growth_normalization B r q x (diagonal_negative B hB) hq heq i

/-- Physical face equilibria of the arbitrary original matrix and intrinsic
vector, with no missing-species growth assumptions. -/
structure FacePhysical (B : Interaction) (r : State) (mask : ℕ) (x : State) : Prop where
  absent : ∀ i, ¬ present mask i → x i = 0
  positive : ∀ i, present mask i → 0 < x i
  resident : ∀ i, present mask i → growth B r x i = 0

theorem physical_normalization (B : Interaction) (r q x : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (mask : ℕ) :
    FacePhysical B r mask x ↔
      CanonicalFacePhysical (normalizedParameters B q) mask (coordinates q x) := by
  constructor
  · intro hx
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (coordinates_zero_iff q x hq i).mpr (hx.absent i hi)
    · intro i hi
      exact (coordinates_positive_iff q x hq i).mpr (hx.positive i hi)
    · intro i hi
      have hz := hx.resident i hi
      rw [original_growth_identity B r q x hB hq heq i] at hz
      exact (mul_eq_zero.mp hz).resolve_left (speed_positive B q (diagonal_negative B hB) hq i).ne'
  · intro hx
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (coordinates_zero_iff q x hq i).mp (hx.absent i hi)
    · intro i hi
      exact (coordinates_positive_iff q x hq i).mp (hx.positive i hi)
    · intro i hi
      rw [original_growth_identity B r q x hB hq heq i, hx.resident i hi, mul_zero]

theorem coordinates_blend (q : State) (w : ProfileAMatrix.Weights) (x y z : State) :
    coordinates q (ProfileAMatrix.blend w x y z) =
      ProfileAMatrix.blend w (coordinates q x) (coordinates q y) (coordinates q z) := by
  funext i
  dsimp [coordinates, ProfileAMatrix.blend]
  ring

/-- The eight actual face populations in canonical species coordinates.
Every alternative face is required physical only when its weight is positive. -/
structure Mixture (B : Interaction) (r : State) where
  sources : ProfileAMatrix.Weights
  terminals : ProfileAMatrix.Weights
  x49 : State
  x57 : State
  x51 : State
  x43 : State
  x46 : State
  x28 : State
  x60 : State
  x29 : State
  physical49 : 0 < sources.s → FacePhysical B r 49 x49
  physical57 : 0 < sources.t → FacePhysical B r 57 x57
  physical51 : 0 < sources.u → FacePhysical B r 51 x51
  physical43 : FacePhysical B r 43 x43
  physical46 : FacePhysical B r 46 x46
  physical28 : 0 < terminals.s → FacePhysical B r 28 x28
  physical60 : 0 < terminals.t → FacePhysical B r 60 x60
  physical29 : 0 < terminals.u → FacePhysical B r 29 x29

namespace Mixture

def A {B : Interaction} {r : State} (v : Mixture B r) : State :=
  ProfileAMatrix.blend v.sources v.x49 v.x57 v.x51

def C {B : Interaction} {r : State} (v : Mixture B r) : State :=
  ProfileAMatrix.blend v.terminals v.x28 v.x60 v.x29

def normalized {B : Interaction} {r : State} (v : Mixture B r) (q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) : CanonicalMixture (normalizedParameters B q) where
  sources := v.sources
  terminals := v.terminals
  x49 := coordinates q v.x49
  x57 := coordinates q v.x57
  x51 := coordinates q v.x51
  x43 := coordinates q v.x43
  x46 := coordinates q v.x46
  x28 := coordinates q v.x28
  x60 := coordinates q v.x60
  x29 := coordinates q v.x29
  physical49 := fun hw => (physical_normalization B r q v.x49 hB hq heq 49).mp (v.physical49 hw)
  physical57 := fun hw => (physical_normalization B r q v.x57 hB hq heq 57).mp (v.physical57 hw)
  physical51 := fun hw => (physical_normalization B r q v.x51 hB hq heq 51).mp (v.physical51 hw)
  physical43 := (physical_normalization B r q v.x43 hB hq heq 43).mp v.physical43
  physical46 := (physical_normalization B r q v.x46 hB hq heq 46).mp v.physical46
  physical28 := fun hw => (physical_normalization B r q v.x28 hB hq heq 28).mp (v.physical28 hw)
  physical60 := fun hw => (physical_normalization B r q v.x60 hB hq heq 60).mp (v.physical60 hw)
  physical29 := fun hw => (physical_normalization B r q v.x29 hB hq heq 29).mp (v.physical29 hw)

theorem normalized_source {B : Interaction} {r : State} (v : Mixture B r) (q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    (v.normalized q hB hq heq).A = coordinates q v.A :=
  (coordinates_blend q v.sources v.x49 v.x57 v.x51).symm

theorem normalized_terminal {B : Interaction} {r : State} (v : Mixture B r) (q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) :
    (v.normalized q hB hq heq).C = coordinates q v.C :=
  (coordinates_blend q v.terminals v.x28 v.x60 v.x29).symm

end Mixture

/-- Six true growth rows for the original coefficients; speeds have not been
discarded or implicitly varied between communities. -/
structure Saturated {B : Interaction} {r : State} (v : Mixture B r) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  eta : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  eta_pos : 0 < eta
  rows : ∀ i : Fin 6, alpha*growth B r v.A i+beta*growth B r v.x43 i+
    gamma*growth B r v.C i+eta*growth B r v.x46 i ≤ 0

def Saturated.normalized {B : Interaction} {r : State} {v : Mixture B r}
    (s : Saturated v) (q : State) (hB : RealizesCanonical B)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, growth B r q i = 0) :
    CanonicalSaturated (v.normalized q hB hq heq) := by
  refine {
    alpha := s.alpha, beta := s.beta, gamma := s.gamma, eta := s.eta,
    alpha_pos := s.alpha_pos, beta_pos := s.beta_pos,
    gamma_pos := s.gamma_pos, eta_pos := s.eta_pos, rows := ?_ }
  intro i
  rw [v.normalized_source, v.normalized_terminal]
  change s.alpha*canonicalGrowth (normalizedParameters B q) (coordinates q v.A) i+
    s.beta*canonicalGrowth (normalizedParameters B q) (coordinates q v.x43) i+
    s.gamma*canonicalGrowth (normalizedParameters B q) (coordinates q v.C) i+
    s.eta*canonicalGrowth (normalizedParameters B q) (coordinates q v.x46) i ≤ 0
  have hi := s.rows i
  rw [original_growth_identity B r q v.A hB hq heq i,
      original_growth_identity B r q v.x43 hB hq heq i,
      original_growth_identity B r q v.C hB hq heq i,
      original_growth_identity B r q v.x46 hB hq heq i] at hi
  have hf : speed B q i *
      (s.alpha*canonicalGrowth (normalizedParameters B q) (coordinates q v.A) i+
       s.beta*canonicalGrowth (normalizedParameters B q) (coordinates q v.x43) i+
       s.gamma*canonicalGrowth (normalizedParameters B q) (coordinates q v.C) i+
       s.eta*canonicalGrowth (normalizedParameters B q) (coordinates q v.x46) i) =
      s.alpha*(speed B q i*canonicalGrowth (normalizedParameters B q) (coordinates q v.A) i)+
      s.beta*(speed B q i*canonicalGrowth (normalizedParameters B q) (coordinates q v.x43) i)+
      s.gamma*(speed B q i*canonicalGrowth (normalizedParameters B q) (coordinates q v.C) i)+
      s.eta*(speed B q i*canonicalGrowth (normalizedParameters B q) (coordinates q v.x46) i) := by ring
  rw [← hf] at hi
  exact nonpos_of_mul_nonpos_right hi (speed_positive B q (diagonal_negative B hB) hq i)

/-- Every real realization of the canonical sign key that admits a positive
equilibrium excludes all49 prescribed physical-face mixture families. -/
theorem exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (v : Mixture B r) (s : Saturated v) : False :=
  canonical_exclusion (normalizedParameters B q) (normalized_representation B q hB hq).1
    (v.normalized q hB hq heq) (s.normalized q hB hq heq)

theorem no_saturated (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (v : Mixture B r) : ¬ Nonempty (Saturated v) := by
  rintro ⟨s⟩
  exact exclusion B r q hB hq heq v s

#print axioms normalized_parametrization
#print axioms normalized_representation
#print axioms original_growth_identity
#print axioms physical_normalization
#print axioms exclusion
#print axioms no_saturated
end
end Maths.SixSpeciesClassification.ProfileARealization
