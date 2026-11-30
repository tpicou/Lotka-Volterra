import Maths.SixSpeciesClassification.BulkAveraged4eExclusion
import Maths.SixSpeciesClassification.ProfileARealization
import Maths.SixSpeciesClassification.ProfileAFlowExistence

/-! Original coefficients for the averaged family.
The display order agrees with the canonical key. Physicality and weighted
growth are transported while retaining the positive speed of each row. -/
namespace Maths.SixSpeciesClassification.Averaged4eRealization

open Maths.Counterexample ProfileACanonical PositiveEquilibriumNormalization

noncomputable section

def pattern (i j : Fin 6) : ArcSign :=
  if i = j ∨ (0x440500400 : Nat).testBit (6*j.val+i.val) then 2
  else if (0x4e4509620 : Nat).testBit (6*j.val+i.val) then 1 else 0

/-- Bits 0, 1 and 2 enable the positive entries at (0,4), (1,2) and (5,2). -/
def variant (o : Fin 8) (i j : Fin 6) : ArcSign :=
  if (o.val.testBit 0 && i == 0 && j == 4) ||
     (o.val.testBit 1 && i == 1 && j == 2) ||
     (o.val.testBit 2 && i == 5 && j == 2) then 1 else pattern i j

def RealizesWith (o : Fin 8) (B : Interaction) : Prop :=
  ∀ i j, RealizesSign (variant o i j) (B i j)

abbrev Realizes := RealizesWith 0

theorem diagonal_negative {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (i : Fin 6) :
    B i i < 0 :=
  (hB i i).2.2 ((by decide : ∀ k j, variant k j j = 2) o i)

/-- A positive arc always leads to a higher rank, giving a global bounded forward flow. -/
def rank : Fin 6 → ℕ := ![2,4,1,5,0,3]

theorem positively_ranked {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) :
    DissipativeBounds.PositiveRanked B rank := by
  have signs : ∀ k i j, variant k i j = 1 → rank j < rank i := by decide
  intro i j _ h
  exact signs o i j ((realizesSign_exact _ _ (hB i j)).2.1.mp h)

def extract (D : Interaction) : BulkAveraged4e.Parameters :=
  ⟨D 0 2, -D 0 5, D 1 5, -D 2 3, D 2 4, D 3 1, D 3 2,
   -D 4 1, -D 4 3, -D 4 5, D 5 0, D 5 4, D 0 4, D 1 2, D 5 2⟩

abbrev params (B : Interaction) (q : State) := extract (interaction B q)

theorem normalized_representation {o : Fin 8} {B : Interaction} (hB : RealizesWith o B)
    (q : State) (hq : ∀ i, 0 < q i) :
    BulkAveraged4e.Positive (params B q) ∧ BulkAveraged4e.matrix (params B q) = interaction B q := by
  have hd := diagonal_negative hB
  have hs (i j : Fin 6) : RealizesSign (variant o i j) (interaction B q i j) := by
    have s := interaction_signs B q hd hq i j
    exact ⟨fun h => s.2.2.mpr ((hB i j).1 h), fun h => s.2.1.mpr ((hB i j).2.1 h),
      fun h => s.1.mpr ((hB i j).2.2 h)⟩
  have nn (i j : Fin 6) (h : variant o i j = 0 ∨ variant o i j = 1) :
      0 ≤ interaction B q i j := by
    rcases h with h | h
    · exact ((hs _ _).1 h).ge
    · exact ((hs _ _).2.1 h).le
  constructor
  · constructor <;> dsimp only [params,extract] <;> first
      | exact (hs _ _).2.1 (by fin_cases o <;> decide)
      | exact neg_pos.mpr ((hs _ _).2.2 (by fin_cases o <;> decide))
      | exact nn _ _ (by fin_cases o <;> decide)
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [BulkAveraged4e.matrix,params,extract]
    all_goals first | exact (diagonal_minus_one B q hd hq _).symm
                    | exact ((hs _ _).1 (by fin_cases o <;> decide)).symm

theorem base_optional_zero {B : Interaction} (hB : Realizes B) (q : State) (hq : ∀ i, 0 < q i) :
    (params B q).u = 0 ∧ (params B q).v = 0 ∧ (params B q).t = 0 := by
  have z (i j : Fin 6) (h : pattern i j = 0) : interaction B q i j = 0 :=
    (interaction_signs B q (diagonal_negative hB) hq i j).2.2.mpr ((hB i j).1 h)
  exact ⟨z 0 4 (by decide), z 1 2 (by decide), z 5 2 (by decide)⟩

theorem original_growth {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q x : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) (i : Fin 6) :
    perCapita B r x i = speed B q i * BulkAveraged4e.growth (params B q) (coordinates q x) i := by
  rw [← growth_fin_six, growth_normalization B r q x (diagonal_negative hB) hq heq,
    normalized_growth_affine, BulkAveraged4e.growth_eq_perCapita]
  simp only [BulkAveraged4e.intrinsic, (normalized_representation hB q hq).2,
    PositiveEquilibriumNormalization.growth, PositiveEquilibriumNormalization.intrinsic]

theorem physical {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) {mask : ℕ} {x : State}
    (hx : ProfileARealization.FacePhysical B r mask x) :
    BulkAveraged4e.FacePhysical (params B q) mask (coordinates q x) := by
  refine ⟨fun i hi => (coordinates_zero_iff q x hq i).mpr (hx.absent i hi),
    fun i hi => (coordinates_positive_iff q x hq i).mpr (hx.positive i hi), ?_⟩
  intro i hi
  have zero : perCapita B r x i = 0 := hx.resident i hi
  rw [original_growth hB r q x hq heq] at zero
  exact (mul_eq_zero.mp zero).resolve_left (speed_positive B q (diagonal_negative hB) hq i).ne'

/-- Weight each of the eight candidate face populations in the original equations.
For either source pool some species has strictly positive total invasion growth. -/
theorem selected_positive_growth {o : Fin 8} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0)
    (extra : ℕ) (branch : extra = 45 ∨ extra = 53)
    (x : ℕ → State) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (src : 0 < w 37 + w 39 + w extra) (term : 0 < w 28 + w 29 + w 60)
    (fix43 : 0 < w 43) (fix58 : 0 < w 58)
    (feasible : ∀ s ∈ [37,39,extra,43,58,28,29,60], 0 < w s →
      ProfileARealization.FacePhysical B r s (x s)) :
    ∃ i, 0 < ([37,39,extra,43,58,28,29,60].map (fun s => w s * perCapita B r (x s) i)).sum := by
  by_contra! saturated
  let p := params B q
  have face (s : ℕ) (hs : s ∈ [37,39,extra,43,58,28,29,60]) (h : 0 < w s) :=
    physical hB r q hq heq (feasible s hs h)
  let block (a b c : ℕ) (habc : 0 < w a + w b + w c)
      (ha : a ∈ [37,39,extra,43,58,28,29,60])
      (hb : b ∈ [37,39,extra,43,58,28,29,60])
      (hc : c ∈ [37,39,extra,43,58,28,29,60]) : BulkAveraged4e.SelectedBlock p a b c :=
    ⟨⟨w a, w b, w c, hw a, hw b, hw c, habc⟩,
      coordinates q (x a), coordinates q (x b), coordinates q (x c),
      face a ha, face b hb, face c hc⟩
  have impossible : BulkAveraged4e.SelectedMixture p extra := {
    source := block 37 39 extra src (by simp) (by simp) (by simp)
    terminal := block 28 29 60 term (by simp) (by simp) (by simp)
    fixed43 := coordinates q (x 43)
    fixed58 := coordinates q (x 58)
    physical43 := face 43 (by simp) fix43
    physical58 := face 58 (by simp) fix58
    bm := w 43
    dm := w 58
    hbm := fix43
    hdm := fix58
    saturated := by
      intro i
      have h := saturated i
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        original_growth hB r q _ hq heq] at h
      apply nonpos_of_mul_nonpos_right _ (speed_positive B q (diagonal_negative hB) hq i)
      dsimp only [block, BulkAveraged4e.SelectedBlock.rate, p]
      linarith only [h] }
  have hp := (normalized_representation hB q hq).1
  rcases branch with rfl | rfl
  · exact BulkAveraged4e.selected_ordinary_exclusion _ hp impossible
  · exact BulkAveraged4e.selected_source53_exclusion _ hp impossible

end
end Maths.SixSpeciesClassification.Averaged4eRealization
