import Maths.SixSpeciesClassification.BulkDistinctExclusion
import Maths.SixSpeciesClassification.ProfileARealization
import Maths.SixSpeciesClassification.ProfileAFlowExistence

/-! Normalize the four-input distinct matrix at a positive equilibrium. -/
namespace Maths.SixSpeciesClassification.DistinctRealization

open Maths.Counterexample ProfileACanonical PositiveEquilibriumNormalization

set_option maxRecDepth 10000

noncomputable section

def pattern (i j : Fin 6) : ArcSign :=
  if i = j ∨ (0x240018400 : Nat).testBit (6*j.val+i.val) then 2
  else if (0x346c18460 : Nat).testBit (6*j.val+i.val) then 1 else 0

/-- Bits 0 through 3 enable m, n, t and p, respectively. -/
def variant (o : Fin 16) (i j : Fin 6) : ArcSign :=
  if (o.val.testBit 0 && i == 2 && j == 1) ||
     (o.val.testBit 1 && i == 0 && j == 4) ||
     (o.val.testBit 2 && i == 0 && j == 3) ||
     (o.val.testBit 3 && i == 5 && j == 1) then 1 else pattern i j

def RealizesWith (o : Fin 16) (B : Interaction) : Prop :=
  ∀ i j, RealizesSign (variant o i j) (B i j)

theorem diagonal_negative {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (i : Fin 6) :
    B i i < 0 :=
  (hB i i).2.2 ((by decide : ∀ k j, variant k j j = 2) o i)

/-- A positive arc always leads to a higher rank, giving a global bounded forward flow. -/
def rank : Fin 6 → ℕ := ![3,2,5,0,1,4]

theorem positively_ranked {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) :
    DissipativeBounds.PositiveRanked B rank := by
  have signs : ∀ k i j, variant k i j = 1 → rank j < rank i := by decide
  intro i j _ h
  exact signs o i j ((realizesSign_exact _ _ (hB i j)).2.1.mp h)

def extract (D : Interaction) : BulkDistinct.Parameters :=
  ⟨D 0 1, -D 0 5, D 1 4, D 2 4, D 2 5, -D 3 2, -D 3 5,
   -D 4 1, -D 4 2, D 4 3, D 5 0, D 5 3, D 2 1, D 0 4, D 0 3, D 5 1⟩

abbrev params (B : Interaction) (q : State) := extract (interaction B q)

theorem normalized_representation {o : Fin 16} {B : Interaction} (hB : RealizesWith o B)
    (q : State) (hq : ∀ i, 0 < q i) :
    BulkDistinct.Positives (params B q) ∧ BulkDistinct.matrix (params B q) = interaction B q := by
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
    fin_cases i <;> fin_cases j <;> simp [BulkDistinct.matrix,params,extract]
    all_goals first | exact (diagonal_minus_one B q hd hq _).symm
                    | exact ((hs _ _).1 (by fin_cases o <;> decide)).symm

theorem original_growth {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q x : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) (i : Fin 6) :
    perCapita B r x i = speed B q i * BulkDistinct.growth (params B q) (coordinates q x) i := by
  rw [← growth_fin_six, growth_normalization B r q x (diagonal_negative hB) hq heq,
    normalized_growth_affine, BulkDistinct.growth_eq_perCapita]
  simp only [BulkDistinct.intrinsic, (normalized_representation hB q hq).2,
    PositiveEquilibriumNormalization.growth, PositiveEquilibriumNormalization.intrinsic]

theorem physical {o : Fin 16} {B : Interaction} (hB : RealizesWith o B) (r q : State)
    (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) {mask : ℕ} {x : State}
    (hx : ProfileARealization.FacePhysical B r mask x) :
    BulkDistinct.FacePhysical (params B q) mask (coordinates q x) := by
  refine ⟨fun i hi => (coordinates_zero_iff q x hq i).mpr (hx.absent i hi),
    fun i hi => (coordinates_positive_iff q x hq i).mpr (hx.positive i hi), ?_⟩
  intro i hi
  have zero : perCapita B r x i = 0 := hx.resident i hi
  rw [original_growth hB r q x hq heq] at zero
  exact (mul_eq_zero.mp zero).resolve_left (speed_positive B q (diagonal_negative hB) hq i).ne'

end

end Maths.SixSpeciesClassification.DistinctRealization
