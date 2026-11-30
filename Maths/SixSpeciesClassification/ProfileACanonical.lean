import Maths.SixSpeciesClassification.OptionalArcs
import Maths.SixSpeciesClassification.ProfileAMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
Exact finite binding of displayed profile A to the classifier key
1c9530a20:140500800. The bit position is 6*source+recipient, exactly as in
pattern_from_masks. No decision procedure over real coefficients is used.
The finite family theorem is the 7 by 7 local support enumeration, not a
claim that these families exhaust the scanner's global root coverage.
-/
namespace Maths.SixSpeciesClassification.ProfileACanonical

abbrev ArcSign := OptionalArcs.ArcSign

def supportKey : Nat := 0x1c9530a20
def negativeKey : Nat := 0x140500800

/-- The displayed-to-canonical permutation used by the exact helper. -/
def sigma : Equiv.Perm (Fin 6) where
  toFun := ![5, 0, 4, 3, 1, 2]
  invFun := ![1, 4, 5, 3, 2, 0]
  left_inv := by decide
  right_inv := by decide

/-- Rows are recipients and columns are sources; diagonals are negative. -/
def canonicalPattern (i j : Fin 6) : ArcSign :=
  if i = j then 2
  else if negativeKey.testBit (6 * j.val + i.val) then 2
  else if supportKey.testBit (6 * j.val + i.val) then 1 else 0

def displayedPattern : Fin 6 → Fin 6 → ArcSign :=
  ![![2, 1, 0, 0, 2, 1],
    ![2, 2, 1, 0, 0, 0],
    ![0, 0, 2, 2, 0, 1],
    ![0, 0, 1, 2, 1, 0],
    ![1, 0, 0, 0, 2, 0],
    ![2, 0, 0, 2, 0, 2]]

/-- All 36 literal entries, including every zero, match the exact key. -/
theorem literal_pattern_binding : ∀ i j : Fin 6,
    displayedPattern i j = canonicalPattern (sigma i) (sigma j) := by decide

theorem key_has_twelve_interactions :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun ij => ij.1 ≠ ij.2 ∧ canonicalPattern ij.1 ij.2 ≠ 0)).card = 12 := by decide

def present (mask : Nat) (i : Fin 6) : Prop := mask.testBit i.val = true

instance presentDecidable (mask : Nat) (i : Fin 6) : Decidable (present mask i) :=
  inferInstanceAs (Decidable (mask.testBit i.val = true))

/-- Move exactly the six species bits with sigma. -/
def mapMask (mask : Nat) : Nat :=
  ∑ i : Fin 6, if present mask i then 2 ^ (sigma i).val else 0

theorem mapMask_lt64 : ∀ mask : Fin 64, mapMask mask.val < 64 := by decide

/-- Resident membership transports in the same direction as the matrix. -/
theorem present_mapMask : ∀ (mask : Fin 64) (i : Fin 6),
    present (mapMask mask.val) (sigma i) ↔ present mask.val i := by decide

theorem present_mapMask_nat (mask : Nat) (hmask : mask < 64) (i : Fin 6) :
    present (mapMask mask) (sigma i) ↔ present mask i :=
  present_mapMask ⟨mask, hmask⟩ i

/-- This same coordinate transport is usable for populations, coefficients,
or growth vectors without a decidable order on their codomain. -/
def pushCoordinates {α : Type*} (x : Fin 6 → α) : Fin 6 → α := x ∘ sigma.symm

@[simp] theorem pushCoordinates_sigma {α : Type*} (x : Fin 6 → α) (i : Fin 6) :
    pushCoordinates x (sigma i) = x i := by simp [pushCoordinates]

def pullCoordinates {α : Type*} (x : Fin 6 → α) : Fin 6 → α := x ∘ sigma

@[simp] theorem push_pull_coordinates {α : Type*} (x : Fin 6 → α) :
    pushCoordinates (pullCoordinates x) = x := by
  funext i; simp [pushCoordinates, pullCoordinates]

theorem mapMask_injective : Function.Injective (fun mask : Fin 64 => mapMask mask.val) := by decide

theorem exact_support_images :
    mapMask 7 = 49 ∧ mapMask 15 = 57 ∧ mapMask 23 = 51 ∧
    mapMask 27 = 43 ∧ mapMask 57 = 46 ∧
    mapMask 44 = 28 ∧ mapMask 45 = 60 ∧ mapMask 46 = 29 := by decide

def sources : Finset Nat := {7, 15, 23}
def terminals : Finset Nat := {44, 45, 46}
def fixed : Finset Nat := {27, 57}

def sourceOptions : Finset (Finset Nat) := sources.powerset.erase ∅
def terminalOptions : Finset (Finset Nat) := terminals.powerset.erase ∅

def displayedFamilies : Finset (Finset Nat) :=
  (sourceOptions ×ˢ terminalOptions).image (fun st => st.1 ∪ fixed ∪ st.2)

def canonicalFamilies : Finset (Finset Nat) :=
  displayedFamilies.image (fun family => family.image mapMask)

theorem source_options_exact (s : Finset Nat) :
    s ∈ sourceOptions ↔ s ⊆ sources ∧ s.Nonempty := by
  simp only [sourceOptions, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  exact and_comm

theorem terminal_options_exact (t : Finset Nat) :
    t ∈ terminalOptions ↔ t ⊆ terminals ∧ t.Nonempty := by
  simp only [terminalOptions, Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
  exact and_comm

/-- The definition includes every and only the nonempty source/terminal
choices with the two fixed faces. -/
theorem displayed_families_exact (family : Finset Nat) :
    family ∈ displayedFamilies ↔
      ∃ s t : Finset Nat, s ⊆ sources ∧ s.Nonempty ∧
        t ⊆ terminals ∧ t.Nonempty ∧ family = s ∪ fixed ∪ t := by
  constructor
  · intro h
    obtain ⟨⟨s, t⟩, hst, heq⟩ := Finset.mem_image.mp h
    obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
    obtain ⟨hss, hsn⟩ := (source_options_exact s).mp hs
    obtain ⟨htt, htn⟩ := (terminal_options_exact t).mp ht
    exact ⟨s, t, hss, hsn, htt, htn, heq.symm⟩
  · rintro ⟨s, t, hss, hsn, htt, htn, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨(s, t), Finset.mem_product.mpr
      ⟨(source_options_exact s).mpr ⟨hss, hsn⟩,
       (terminal_options_exact t).mpr ⟨htt, htn⟩⟩, rfl⟩

theorem option_counts : sourceOptions.card = 7 ∧ terminalOptions.card = 7 := by decide

theorem exactly_49_displayed_families : displayedFamilies.card = 49 := by decide

theorem exactly_49_canonical_families : canonicalFamilies.card = 49 := by decide

/-- An independently displayed canonical-side enumeration, with fixed
supports 43 and 46, agrees exactly with the transported family set. -/
theorem canonical_family_product : canonicalFamilies =
    ((({49, 57, 51} : Finset Nat).powerset.erase ∅) ×ˢ
     (({28, 60, 29} : Finset Nat).powerset.erase ∅)).image
      (fun st => st.1 ∪ ({43, 46} : Finset Nat) ∪ st.2) := by decide

theorem family_mapping_injective : ∀ f ∈ displayedFamilies, ∀ g ∈ displayedFamilies,
    f.image mapMask = g.image mapMask → f = g := by decide

theorem canonical_families_exact (family : Finset Nat) :
    family ∈ canonicalFamilies ↔
      ∃ displayed ∈ displayedFamilies, displayed.image mapMask = family := by
  exact Finset.mem_image

theorem displayed_supports_are_proper : ∀ family ∈ displayedFamilies,
    ∀ mask ∈ family, 0 < mask ∧ mask < 63 := by decide

theorem canonical_supports_are_proper : ∀ family ∈ canonicalFamilies,
    ∀ mask ∈ family, 0 < mask ∧ mask < 63 := by decide

theorem family_size_bounds : ∀ family ∈ displayedFamilies,
    4 ≤ family.card ∧ family.card ≤ 8 := by decide

/-- A sign assertion about a real entry, without making real comparison a
finite decision procedure. -/
def RealizesSign (sign : ArcSign) (entry : ℝ) : Prop :=
  (sign = 0 → entry = 0) ∧ (sign = 1 → 0 < entry) ∧ (sign = 2 → entry < 0)

theorem realizesSign_exact (sign : ArcSign) (entry : ℝ) (h : RealizesSign sign entry) :
    (entry = 0 ↔ sign = 0) ∧ (0 < entry ↔ sign = 1) ∧ (entry < 0 ↔ sign = 2) := by
  fin_cases sign
  · have hx := h.1 rfl
    rw [hx]; norm_num
  · have hx := h.2.1 rfl
    have hn : entry ≠ 0 := ne_of_gt hx
    have hnot : ¬ entry < 0 := not_lt_of_ge (le_of_lt hx)
    simp [hx, hn, hnot]
  · have hx := h.2.2 rfl
    have hn : entry ≠ 0 := ne_of_lt hx
    have hnot : ¬ 0 < entry := not_lt_of_ge (le_of_lt hx)
    simp [hx, hn, hnot]

theorem displayed_matrix_realizes (p : ProfileAExclusion.Parameters)
    (hp : ProfileAExclusion.Positive p) (i j : Fin 6) :
    RealizesSign (displayedPattern i j) (ProfileAMatrix.matrix p i j) := by
  have ha := hp.a; have hb := hp.b; have hc := hp.c; have hd := hp.d
  have he := hp.e; have hf := hp.f; have hg := hp.g; have hh := hp.h
  have hi := hp.i; have hj := hp.j; have hk := hp.k; have hl := hp.l
  fin_cases i <;> fin_cases j <;>
    simp [RealizesSign, displayedPattern, ProfileAMatrix.matrix, *]

def canonicalMatrix (p : ProfileAExclusion.Parameters) : Fin 6 → Fin 6 → ℝ :=
  fun i j => ProfileAMatrix.matrix p (sigma.symm i) (sigma.symm j)

def canonicalIntrinsic (p : ProfileAExclusion.Parameters) : ProfileAMatrix.State :=
  fun i => -∑ j, canonicalMatrix p i j

def canonicalGrowth (p : ProfileAExclusion.Parameters) (x : ProfileAMatrix.State) :
    ProfileAMatrix.State := fun i => canonicalIntrinsic p i + ∑ j, canonicalMatrix p i j * x j

/-- Every positive choice of the twelve magnitudes realizes the exact
canonical key; both positive and negative entries and every zero are bound. -/
theorem canonical_matrix_realizes (p : ProfileAExclusion.Parameters)
    (hp : ProfileAExclusion.Positive p) (i j : Fin 6) :
    RealizesSign (canonicalPattern i j) (canonicalMatrix p i j) := by
  have h := displayed_matrix_realizes p hp (sigma.symm i) (sigma.symm j)
  rw [literal_pattern_binding, sigma.apply_symm_apply, sigma.apply_symm_apply] at h
  exact h

theorem canonical_matrix_exact_signs (p : ProfileAExclusion.Parameters)
    (hp : ProfileAExclusion.Positive p) (i j : Fin 6) :
    (canonicalMatrix p i j = 0 ↔ canonicalPattern i j = 0) ∧
    (0 < canonicalMatrix p i j ↔ canonicalPattern i j = 1) ∧
    (canonicalMatrix p i j < 0 ↔ canonicalPattern i j = 2) :=
  realizesSign_exact _ _ (canonical_matrix_realizes p hp i j)

theorem canonical_intrinsic_push (p : ProfileAExclusion.Parameters) (i : Fin 6) :
    canonicalIntrinsic p (sigma i) = ProfileAMatrix.intrinsic p i := by
  unfold canonicalIntrinsic canonicalMatrix ProfileAMatrix.intrinsic
  simp only [sigma.symm_apply_apply]
  rw [Equiv.sum_comp sigma.symm]

/-- The actual affine growth, including r=-B1, commutes with relabeling. -/
theorem canonical_growth_push (p : ProfileAExclusion.Parameters)
    (x : ProfileAMatrix.State) (i : Fin 6) :
    canonicalGrowth p (pushCoordinates x) (sigma i) = ProfileAMatrix.growth p x i := by
  unfold canonicalGrowth
  rw [canonical_intrinsic_push]
  simp only [canonicalMatrix, sigma.symm_apply_apply, pushCoordinates, Function.comp_apply]
  have hs := Equiv.sum_comp sigma.symm (fun j : Fin 6 => ProfileAMatrix.matrix p i j * x j)
  exact (congrArg (fun r : ℝ => ProfileAMatrix.intrinsic p i + r) hs).trans
    (ProfileAMatrix.growth_eq_perCapita p x i).symm

structure CanonicalFacePhysical (p : ProfileAExclusion.Parameters) (mask : Nat)
    (x : ProfileAMatrix.State) : Prop where
  absent : ∀ i, ¬ present mask i → x i = 0
  positive : ∀ i, present mask i → 0 < x i
  resident : ∀ i, present mask i → canonicalGrowth p x i = 0

/-- Actual physical face hypotheses transport in both directions. The
mask bound is the only finite premise; no equilibrium formula is assumed. -/
theorem physical_face_transport (p : ProfileAExclusion.Parameters) (mask : Nat)
    (hmask : mask < 64) (x : ProfileAMatrix.State) :
    ProfileAMatrix.FacePhysical p mask x ↔
      CanonicalFacePhysical p (mapMask mask) (pushCoordinates x) := by
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      apply hx.absent (sigma.symm i)
      intro hp
      apply hi
      have ht := (present_mapMask_nat mask hmask (sigma.symm i)).mpr hp
      simpa only [sigma.apply_symm_apply] using ht
    · intro i hi
      apply hx.positive (sigma.symm i)
      apply (present_mapMask_nat mask hmask (sigma.symm i)).mp
      simpa only [sigma.apply_symm_apply] using hi
    · intro i hi
      have hp : ProfileAMatrix.Present mask (sigma.symm i) := by
        apply (present_mapMask_nat mask hmask (sigma.symm i)).mp
        simpa only [sigma.apply_symm_apply] using hi
      have he := canonical_growth_push p x (sigma.symm i)
      simpa only [sigma.apply_symm_apply] using he.trans (hx.resident _ hp)
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hn : ¬ present (mapMask mask) (sigma i) := by
        intro hp
        exact hi ((present_mapMask_nat mask hmask i).mp hp)
      simpa only [pushCoordinates_sigma] using hx.absent (sigma i) hn
    · intro i hi
      have hp := (present_mapMask_nat mask hmask i).mpr hi
      simpa only [pushCoordinates_sigma] using hx.positive (sigma i) hp
    · intro i hi
      have hp := (present_mapMask_nat mask hmask i).mpr hi
      rw [← canonical_growth_push p x i]
      exact hx.resident (sigma i) hp

theorem canonical_growth_pull (p : ProfileAExclusion.Parameters)
    (x : ProfileAMatrix.State) (i : Fin 6) :
    canonicalGrowth p x (sigma i) = ProfileAMatrix.growth p (pullCoordinates x) i := by
  simpa only [push_pull_coordinates] using canonical_growth_push p (pullCoordinates x) i

theorem physical_face_pull (p : ProfileAExclusion.Parameters) (mask : Nat)
    (hmask : mask < 64) (x : ProfileAMatrix.State)
    (hx : CanonicalFacePhysical p (mapMask mask) x) :
    ProfileAMatrix.FacePhysical p mask (pullCoordinates x) := by
  apply (physical_face_transport p mask hmask (pullCoordinates x)).mpr
  simpa only [push_pull_coordinates] using hx

/-- Actual populations are now given directly in canonical coordinates.
Optional faces are required physical exactly when their normalized weight
is positive; zero-weight populations may be arbitrary. -/
structure CanonicalMixture (p : ProfileAExclusion.Parameters) where
  sources : ProfileAMatrix.Weights
  terminals : ProfileAMatrix.Weights
  x49 : ProfileAMatrix.State
  x57 : ProfileAMatrix.State
  x51 : ProfileAMatrix.State
  x43 : ProfileAMatrix.State
  x46 : ProfileAMatrix.State
  x28 : ProfileAMatrix.State
  x60 : ProfileAMatrix.State
  x29 : ProfileAMatrix.State
  physical49 : 0 < sources.s → CanonicalFacePhysical p 49 x49
  physical57 : 0 < sources.t → CanonicalFacePhysical p 57 x57
  physical51 : 0 < sources.u → CanonicalFacePhysical p 51 x51
  physical43 : CanonicalFacePhysical p 43 x43
  physical46 : CanonicalFacePhysical p 46 x46
  physical28 : 0 < terminals.s → CanonicalFacePhysical p 28 x28
  physical60 : 0 < terminals.t → CanonicalFacePhysical p 60 x60
  physical29 : 0 < terminals.u → CanonicalFacePhysical p 29 x29

namespace CanonicalMixture

def A {p : ProfileAExclusion.Parameters} (v : CanonicalMixture p) : ProfileAMatrix.State :=
  ProfileAMatrix.blend v.sources v.x49 v.x57 v.x51

def C {p : ProfileAExclusion.Parameters} (v : CanonicalMixture p) : ProfileAMatrix.State :=
  ProfileAMatrix.blend v.terminals v.x28 v.x60 v.x29

def toDisplayed {p : ProfileAExclusion.Parameters} (v : CanonicalMixture p) :
    ProfileAMatrix.Mixture p := by
  have h7 : mapMask 7 = 49 := by decide
  have h15 : mapMask 15 = 57 := by decide
  have h23 : mapMask 23 = 51 := by decide
  have h27 : mapMask 27 = 43 := by decide
  have h57 : mapMask 57 = 46 := by decide
  have h44 : mapMask 44 = 28 := by decide
  have h45 : mapMask 45 = 60 := by decide
  have h46 : mapMask 46 = 29 := by decide
  refine {
    sources := v.sources, terminals := v.terminals,
    x7 := pullCoordinates v.x49, x15 := pullCoordinates v.x57,
    x23 := pullCoordinates v.x51, x27 := pullCoordinates v.x43,
    x57 := pullCoordinates v.x46, x44 := pullCoordinates v.x28,
    x45 := pullCoordinates v.x60, x46 := pullCoordinates v.x29,
    physical7 := ?_, physical15 := ?_, physical23 := ?_,
    physical27 := ?_, physical57 := ?_,
    physical44 := ?_, physical45 := ?_, physical46 := ?_ }
  · intro h
    apply physical_face_pull p 7 (by decide)
    simpa only [h7] using v.physical49 h
  · intro h
    apply physical_face_pull p 15 (by decide)
    simpa only [h15] using v.physical57 h
  · intro h
    apply physical_face_pull p 23 (by decide)
    simpa only [h23] using v.physical51 h
  · apply physical_face_pull p 27 (by decide)
    simpa only [h27] using v.physical43
  · apply physical_face_pull p 57 (by decide)
    simpa only [h57] using v.physical46
  · intro h
    apply physical_face_pull p 44 (by decide)
    simpa only [h44] using v.physical28 h
  · intro h
    apply physical_face_pull p 45 (by decide)
    simpa only [h45] using v.physical60 h
  · intro h
    apply physical_face_pull p 46 (by decide)
    simpa only [h46] using v.physical29 h

theorem displayed_source {p : ProfileAExclusion.Parameters} (v : CanonicalMixture p) :
    v.toDisplayed.A = pullCoordinates v.A := rfl

theorem displayed_terminal {p : ProfileAExclusion.Parameters} (v : CanonicalMixture p) :
    v.toDisplayed.C = pullCoordinates v.C := rfl

end CanonicalMixture

/-- The six full growth inequalities in the canonical species order. -/
structure CanonicalSaturated {p : ProfileAExclusion.Parameters} (v : CanonicalMixture p) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  eta : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  eta_pos : 0 < eta
  rows : ∀ i : Fin 6,
    alpha * canonicalGrowth p v.A i + beta * canonicalGrowth p v.x43 i +
    gamma * canonicalGrowth p v.C i + eta * canonicalGrowth p v.x46 i ≤ 0

def CanonicalSaturated.toDisplayed {p : ProfileAExclusion.Parameters} {v : CanonicalMixture p}
    (s : CanonicalSaturated v) : ProfileAMatrix.Saturated v.toDisplayed := by
  refine {
    alpha := s.alpha, beta := s.beta, gamma := s.gamma, eta := s.eta,
    alpha_pos := s.alpha_pos, beta_pos := s.beta_pos,
    gamma_pos := s.gamma_pos, eta_pos := s.eta_pos, rows := ?_ }
  intro i
  change s.alpha * ProfileAMatrix.growth p (pullCoordinates v.A) i +
    s.beta * ProfileAMatrix.growth p (pullCoordinates v.x43) i +
    s.gamma * ProfileAMatrix.growth p (pullCoordinates v.C) i +
    s.eta * ProfileAMatrix.growth p (pullCoordinates v.x46) i ≤ 0
  simpa only [canonical_growth_pull] using s.rows (sigma i)

/-- The exact-key local exclusion now starts from actual canonical physical
faces and the six original growth inequalities. Its 49 support choices are
the independently verified finite family set above. -/
theorem canonical_exclusion (p : ProfileAExclusion.Parameters)
    (hp : ProfileAExclusion.Positive p) (v : CanonicalMixture p)
    (s : CanonicalSaturated v) : False :=
  ProfileAMatrix.exclusion p hp v.toDisplayed s.toDisplayed

theorem no_canonical_saturated (p : ProfileAExclusion.Parameters)
    (hp : ProfileAExclusion.Positive p) (v : CanonicalMixture p) :
    ¬ Nonempty (CanonicalSaturated v) := by
  rintro ⟨s⟩
  exact canonical_exclusion p hp v s

end Maths.SixSpeciesClassification.ProfileACanonical
