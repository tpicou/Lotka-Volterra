import Maths.SixSpeciesClassification.ProfileAActualMeans
import Maths.SixSpeciesClassification.InvariantPhysicalMeans

/-! Regroup a single invariant probability's exact support cells into the
profile A exclusion. The support and block-mass hypotheses are explicit:
this module does not assert completeness of the external scanner's roots.
All populations and growth rates use the original coefficient realization. -/
open MeasureTheory Set
open scoped BoundedContinuousFunction
namespace Maths.SixSpeciesClassification.ProfileASupportCoverage
open ProfileARealization PositiveEquilibriumNormalization
open ProfileACanonical (present)
noncomputable section

abbrev Cell := Finset (Fin 6)

/-- Decode exactly the species bits, in canonical coordinates. -/
def support (mask : ℕ) : Cell := Finset.univ.filter (present mask)

@[simp] theorem mem_support (mask : ℕ) (i : Fin 6) :
    i ∈ support mask ↔ present mask i := by simp [support]

def selectedCells : Finset Cell :=
  {support 49, support 57, support 51, support 43, support 46,
   support 28, support 60, support 29}

theorem selected_cells_card : selectedCells.card = 8 := by decide

theorem selected_cells_proper : ∀ S ∈ selectedCells, S ≠ ∅ ∧ S ≠ Finset.univ := by
  decide

/-- Every current analytic manifest cut is one of the already proved local
families. This finite binding does not certify the four arithmetic branches. -/
def manifestFamilies : Finset (Finset ℕ) :=
  {{43,46,49,51,60}, {43,46,49,60}, {43,46,57,60},
   {28,29,43,46,57}, {28,43,46,57}, {28,29,43,46,49},
   {28,29,43,46,49,51}, {28,43,46,49}, {28,43,46,49,51}}

theorem manifest_family_count : manifestFamilies.card = 9 := by decide

theorem manifest_families_valid : manifestFamilies ⊆ ProfileACanonical.canonicalFamilies := by
  decide

def sourceMass (w : Cell → ℝ) : ℝ := w (support 49)+w (support 57)+w (support 51)
def terminalMass (w : Cell → ℝ) : ℝ := w (support 28)+w (support 60)+w (support 29)

/-- No total-mass normalization is required; only the two alternative blocks
are normalized, and their original positive masses are retained. -/
def normalizeTriple (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : 0 < a+b+c) : ProfileAMatrix.Weights where
  s := a/(a+b+c)
  t := b/(a+b+c)
  u := c/(a+b+c)
  hs := div_nonneg ha hsum.le
  ht := div_nonneg hb hsum.le
  hu := div_nonneg hc hsum.le
  normalized := by rw [← add_div, ← add_div, div_self hsum.ne']

theorem normalized_triple_growth (B : Interaction) (r : State) (x y z : State)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : 0 < a+b+c) (i : Fin 6) :
    (a+b+c)*growth B r (ProfileAMatrix.blend (normalizeTriple a b c ha hb hc hsum) x y z) i =
      a*growth B r x i+b*growth B r y i+c*growth B r z i := by
  rw [ProfileAActualMeans.growth_blend]
  dsimp [normalizeTriple]
  field_simp

/-- The finite sum over all 64 exact support cells reduces to the eight
selected terms only after the omitted cells are proved to have zero mass. -/
theorem supported_sum (w : Cell → ℝ) (f : Cell → ℝ)
    (hout : ∀ S, S ∉ selectedCells → w S = 0) :
    ∑ S, w S*f S =
      w (support 49)*f (support 49)+w (support 57)*f (support 57)+
      w (support 51)*f (support 51)+w (support 43)*f (support 43)+
      w (support 46)*f (support 46)+w (support 28)*f (support 28)+
      w (support 60)*f (support 60)+w (support 29)*f (support 29) := by
  classical
  have hrestrict : (∑ S, w S*f S) = ∑ S ∈ selectedCells, w S*f S := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    rw [hout S hS, zero_mul]
  rw [hrestrict]
  simp (disch := decide) only [selectedCells, Finset.sum_insert, Finset.sum_singleton]
  ring

/-- Construct the original-coefficient physical mixture directly from a
64-cell family. Positive-weight alternatives alone need physicality. -/
def mixtureOfCells (B : Interaction) (r : State) (w : Cell → ℝ) (x : Cell → State)
    (hw : ∀ S, 0 ≤ w S) (ha : 0 < sourceMass w) (hc : 0 < terminalMass w)
    (hb : 0 < w (support 43)) (he : 0 < w (support 46))
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask))) :
    Mixture B r where
  sources := normalizeTriple _ _ _ (hw _) (hw _) (hw _) ha
  terminals := normalizeTriple _ _ _ (hw _) (hw _) (hw _) hc
  x49 := x (support 49)
  x57 := x (support 57)
  x51 := x (support 51)
  x43 := x (support 43)
  x46 := x (support 46)
  x28 := x (support 28)
  x60 := x (support 60)
  x29 := x (support 29)
  physical49 := fun h => hphysical 49 ((div_pos_iff_of_pos_right ha).mp h)
  physical57 := fun h => hphysical 57 ((div_pos_iff_of_pos_right ha).mp h)
  physical51 := fun h => hphysical 51 ((div_pos_iff_of_pos_right ha).mp h)
  physical43 := hphysical 43 hb
  physical46 := hphysical 46 he
  physical28 := fun h => hphysical 28 ((div_pos_iff_of_pos_right hc).mp h)
  physical60 := fun h => hphysical 60 ((div_pos_iff_of_pos_right hc).mp h)
  physical29 := fun h => hphysical 29 ((div_pos_iff_of_pos_right hc).mp h)

/-- A saturated finite mixture on these cells contradicts the actual profile
A equations. The support restriction and four positive block masses remain
visible hypotheses, rather than inferred from a solver status. -/
theorem physical_cells_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (w : Cell → ℝ) (x : Cell → State)
    (hw : ∀ S, 0 ≤ w S) (hout : ∀ S, S ∉ selectedCells → w S = 0)
    (ha : 0 < sourceMass w) (hc : 0 < terminalMass w)
    (hb : 0 < w (support 43)) (he : 0 < w (support 46))
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hrows : ∀ i, ∑ S, w S*growth B r (x S) i ≤ 0) : False := by
  dsimp only [sourceMass] at ha
  dsimp only [terminalMass] at hc
  let v := mixtureOfCells B r w x hw ha hc hb he hphysical
  apply ProfileARealization.exclusion B r q hB hq heq v
  refine {
    alpha := sourceMass w
    beta := w (support 43)
    gamma := terminalMass w
    eta := w (support 46)
    alpha_pos := ha
    beta_pos := hb
    gamma_pos := hc
    eta_pos := he
    rows := ?_ }
  intro i
  change sourceMass w*growth B r
    (ProfileAMatrix.blend (normalizeTriple _ _ _ (hw _) (hw _) (hw _) ha)
      (x (support 49)) (x (support 57)) (x (support 51))) i+
    w (support 43)*growth B r (x (support 43)) i+
    terminalMass w*growth B r
    (ProfileAMatrix.blend (normalizeTriple _ _ _ (hw _) (hw _) (hw _) hc)
      (x (support 28)) (x (support 60)) (x (support 29))) i+
    w (support 46)*growth B r (x (support 46)) i ≤ 0
  unfold sourceMass terminalMass
  rw [normalized_triple_growth, normalized_triple_growth]
  have hr := hrows i
  rw [supported_sum w (fun S => growth B r (x S) i) hout] at hr
  linarith

/-- Kernel-checked finite coverage of all 49 *local* alternative families:
both fixed faces occur, both alternative blocks are nonempty, and every
chosen face is among the eight canonical supports. -/
theorem canonical_family_gates : ∀ family ∈ ProfileACanonical.canonicalFamilies,
    43 ∈ family ∧ 46 ∈ family ∧
    (49 ∈ family ∨ 57 ∈ family ∨ 51 ∈ family) ∧
    (28 ∈ family ∨ 60 ∈ family ∨ 29 ∈ family) ∧
    (∀ mask ∈ family, support mask ∈ selectedCells) := by decide

/-- A local family certificate is consumed semantically: arbitrary
nonnegative weights with exactly that positive support are ruled out using
physical original-coordinate faces and the six actual growth inequalities. -/
theorem physical_family_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (family : Finset ℕ)
    (hfamily : family ∈ ProfileACanonical.canonicalFamilies)
    (w : Cell → ℝ) (x : Cell → State) (hw : ∀ S, 0 ≤ w S)
    (hpositive : ∀ mask ∈ family, 0 < w (support mask))
    (hout : ∀ S, (∀ mask ∈ family, S ≠ support mask) → w S = 0)
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hrows : ∀ i, ∑ S, w S*growth B r (x S) i ≤ 0) : False := by
  obtain ⟨h43,h46,hsource,hterminal,hselected⟩ := canonical_family_gates family hfamily
  have hzero : ∀ S, S ∉ selectedCells → w S = 0 := by
    intro S hS
    apply hout S
    intro mask hm heq
    exact hS (heq.symm ▸ hselected mask hm)
  have ha : 0 < sourceMass w := by
    have h49 := hw (support 49)
    have h57 := hw (support 57)
    have h51 := hw (support 51)
    rcases hsource with hs | hs | hs
    · have hp := hpositive 49 hs
      dsimp [sourceMass]
      linarith
    · have hp := hpositive 57 hs
      dsimp [sourceMass]
      linarith
    · have hp := hpositive 51 hs
      dsimp [sourceMass]
      linarith
  have hc : 0 < terminalMass w := by
    have h28 := hw (support 28)
    have h60 := hw (support 60)
    have h29 := hw (support 29)
    rcases hterminal with hs | hs | hs
    · have hp := hpositive 28 hs
      dsimp [terminalMass]
      linarith
    · have hp := hpositive 60 hs
      dsimp [terminalMass]
      linarith
    · have hp := hpositive 29 hs
      dsimp [terminalMass]
      linarith
  exact physical_cells_exclusion B r q hB hq heq w x hw hzero ha hc
    (hpositive 43 h43) (hpositive 46 h46) hphysical hrows

/-- In particular, all nine analytic cuts in the current four-root manifest
have a proved consumer. The four residual arithmetic obligations and the
semantic completeness of the root enumeration remain separate obligations. -/
theorem manifest_family_exclusion (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (family : Finset ℕ)
    (hfamily : family ∈ manifestFamilies)
    (w : Cell → ℝ) (x : Cell → State) (hw : ∀ S, 0 ≤ w S)
    (hpositive : ∀ mask ∈ family, 0 < w (support mask))
    (hout : ∀ S, (∀ mask ∈ family, S ≠ support mask) → w S = 0)
    (hphysical : ∀ mask, 0 < w (support mask) → FacePhysical B r mask (x (support mask)))
    (hrows : ∀ i, ∑ S, w S*growth B r (x S) i ≤ 0) : False :=
  physical_family_exclusion B r q hB hq heq family (manifest_families_valid hfamily)
    w x hw hpositive hout hphysical hrows

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- Conditional means in a single original invariant probability supply the
physical faces consumed by the finite local exclusion. -/
theorem conditional_mean_physical (μ : ProbabilityMeasure X) (v : Fin 6 → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : Interaction) (r : State) (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*growth B r (fun j => v j (F t x)) i) t)
    (mask : ℕ) (hm : 0 < InvariantPhysicalMeans.weight μ v (support mask)) :
    FacePhysical B r mask (InvariantPhysicalMeans.faceMean μ v (support mask)) := by
  have hp := InvariantPhysicalMeans.physical_face_mean μ v F hF h0 hinv B r
    (fun _ => 1) (by intro i; norm_num) hnonneg (by
      intro i x t ht
      simpa only [one_mul, ResidentMeanBridge.affineGrowth, growth] using hode i x t ht)
    (support mask) hm
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact hp.2 i (by simpa only [mem_support] using hi)
  · intro i hi
    exact (hp.1 i ((mem_support mask i).mpr hi)).1
  · intro i hi
    exact (hp.1 i ((mem_support mask i).mpr hi)).2

/-- One invariant probability cannot have all six actual mean growth rates
nonpositive when its exact-support masses satisfy the stated profile A
coverage gates. The original measure itself is never replaced by point
masses; only its affine growth integrals are reconstructed. -/
theorem invariant_probability_exclusion (μ : ProbabilityMeasure X) (v : Fin 6 → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : Interaction) (r q : State) (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*growth B r (fun j => v j (F t x)) i) t)
    (hout : ∀ S, S ∉ selectedCells → InvariantPhysicalMeans.weight μ v S = 0)
    (ha : 0 < sourceMass (InvariantPhysicalMeans.weight μ v))
    (hc : 0 < terminalMass (InvariantPhysicalMeans.weight μ v))
    (hb : 0 < InvariantPhysicalMeans.weight μ v (support 43))
    (he : 0 < InvariantPhysicalMeans.weight μ v (support 46))
    (hrows : ∀ i, (∫ x, growth B r (fun j => v j x) i ∂(μ : Measure X)) ≤ 0) : False := by
  apply physical_cells_exclusion B r q hB hq heq
    (InvariantPhysicalMeans.weight μ v) (InvariantPhysicalMeans.faceMean μ v)
    (InvariantPhysicalMeans.weight_nonnegative μ v) hout ha hc hb he
    (conditional_mean_physical μ v F hF h0 hinv B r hnonneg hode)
  intro i
  have hr := hrows i
  change (∫ x, ResidentMeanBridge.affineGrowth B r (fun j => v j x) i ∂(μ : Measure X)) ≤ 0 at hr
  rw [InvariantPhysicalMeans.growth_reconstruction] at hr
  exact hr

/-- A checked local family now applies directly to the exact support
partition of one original invariant probability. No selected conditional
probabilities or separately postulated physical mean vectors are inputs. -/
theorem invariant_family_exclusion (μ : ProbabilityMeasure X) (v : Fin 6 → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : Interaction) (r q : State) (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*growth B r (fun j => v j (F t x)) i) t)
    (family : Finset ℕ) (hfamily : family ∈ ProfileACanonical.canonicalFamilies)
    (hpositive : ∀ mask ∈ family, 0 < InvariantPhysicalMeans.weight μ v (support mask))
    (hout : ∀ S, (∀ mask ∈ family, S ≠ support mask) → InvariantPhysicalMeans.weight μ v S = 0)
    (hrows : ∀ i, (∫ x, growth B r (fun j => v j x) i ∂(μ : Measure X)) ≤ 0) : False := by
  apply physical_family_exclusion B r q hB hq heq family hfamily
    (InvariantPhysicalMeans.weight μ v) (InvariantPhysicalMeans.faceMean μ v)
    (InvariantPhysicalMeans.weight_nonnegative μ v) hpositive hout
    (conditional_mean_physical μ v F hF h0 hinv B r hnonneg hode)
  intro i
  have hr := hrows i
  change (∫ x, ResidentMeanBridge.affineGrowth B r (fun j => v j x) i ∂(μ : Measure X)) ≤ 0 at hr
  rw [InvariantPhysicalMeans.growth_reconstruction] at hr
  exact hr

/-- The exclusion supplies an actual positive species mean growth rate for
every invariant probability whose positive support cells form a local family.
There is no assertion here of a common Lyapunov weight or a uniform margin. -/
theorem invariant_family_positive_rate (μ : ProbabilityMeasure X) (v : Fin 6 → X →ᵇ ℝ)
    (F : ℝ → X → X) (hF : Continuous (Function.uncurry F)) (h0 : ∀ x, F 0 x = x)
    (hinv : ∀ t ∈ Icc (0:ℝ) 1, MeasurePreserving (F t) μ μ)
    (B : Interaction) (r q : State) (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) (hnonneg : ∀ i x, 0 ≤ v i x)
    (hode : ∀ i x, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => v i (F s x))
      (v i (F t x)*growth B r (fun j => v j (F t x)) i) t)
    (family : Finset ℕ) (hfamily : family ∈ ProfileACanonical.canonicalFamilies)
    (hpositive : ∀ mask ∈ family, 0 < InvariantPhysicalMeans.weight μ v (support mask))
    (hout : ∀ S, (∀ mask ∈ family, S ≠ support mask) → InvariantPhysicalMeans.weight μ v S = 0) :
    ∃ i, 0 < ∫ x, growth B r (fun j => v j x) i ∂(μ : Measure X) := by
  by_contra hn
  push_neg at hn
  exact invariant_family_exclusion μ v F hF h0 hinv B r q hB hq heq hnonneg hode
    family hfamily hpositive hout hn

#print axioms physical_cells_exclusion
#print axioms invariant_probability_exclusion
#print axioms physical_family_exclusion
#print axioms invariant_family_positive_rate
end
end Maths.SixSpeciesClassification.ProfileASupportCoverage
