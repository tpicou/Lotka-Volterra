import Maths.SixSpeciesClassification.ProfileAUVWExclusion
import Maths.SixSpeciesClassification.ProfileARealization
import Maths.SixSpeciesClassification.ProfileAFlowExistence

/-! Original-coefficient realizations of the seven nonempty Profile A specializations. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWRealization
open Maths.Counterexample ProfileACanonical
open PositiveEquilibriumNormalization
noncomputable section

inductive Relative | uw | vw | uvw | w | u | v | uv deriving DecidableEq

def keys : Relative → ℕ × ℕ
  | .uw => (0x3639b0520, 0x140900500)
  | .vw => (0x663d12160, 0x440c12000)
  | .uvw => (0x5698f2620, 0x440030600)
  | .w => (0x66a903320, 0x268000300)
  | .u => (0x1e9530a20, 0x140500800)
  | .v => (0x4e5509a20, 0x440500800)
  | .uv => (0x2e5c58920, 0x240018800)

def pattern (k : Relative) (i j : Fin 6) : ArcSign :=
  if i = j ∨ (keys k).2.testBit (6*j.val+i.val) then 2
  else if (keys k).1.testBit (6*j.val+i.val) then 1 else 0

def Realizes (k : Relative) (B : Interaction) : Prop :=
  ∀ i j, RealizesSign (pattern k i j) (B i j)

def permutation : Relative → Equiv.Perm (Fin 6)
  | .uw => ⟨![5,0,4,1,3,2], ![1,3,5,4,2,0], by decide, by decide⟩
  | .vw => ⟨![5,0,1,2,3,4], ![1,2,3,4,5,0], by decide, by decide⟩
  | .uvw => ⟨![5,0,3,1,2,4], ![1,3,4,2,5,0], by decide, by decide⟩
  | .w => ⟨![5,0,2,1,4,3], ![1,3,2,5,4,0], by decide, by decide⟩
  | .u => ⟨![5,0,4,3,1,2], ![1,4,5,3,2,0], by decide, by decide⟩
  | .v => ⟨![5,0,2,3,1,4], ![1,4,2,3,5,0], by decide, by decide⟩
  | .uv => ⟨![5,0,4,2,1,3], ![1,4,3,5,2,0], by decide, by decide⟩

def optionalDisplay (u v w : Bool) : Fin 6 → Fin 6 → ArcSign :=
  !![2,1,(if u then 1 else 0),0,2,1;
     2,2,1,0,0,(if v then 1 else 0);
     0,0,2,2,0,1; 0,0,1,2,1,0; 1,0,0,0,2,0; 2,0,0,2,(if w then 2 else 0),2]

def display : Relative → Fin 6 → Fin 6 → ArcSign
  | .uw => optionalDisplay true false true
  | .vw => optionalDisplay false true true
  | .uvw => optionalDisplay true true true
  | .w => optionalDisplay false false true
  | .u => optionalDisplay true false false
  | .v => optionalDisplay false true false
  | .uv => optionalDisplay true true false

theorem key_binding (k : Relative) : ∀ i j, display k i j =
    pattern k (permutation k i) (permutation k j) := by cases k <;> decide

theorem diagonal_negative {k : Relative} {B : Interaction} (hB : Realizes k B) (i : Fin 6) :
    B i i < 0 := (hB i i).2.2 (by simp [pattern])

def rank (k : Relative) (i : Fin 6) : ℕ :=
  (![3,2,1,5,4,0] : Fin 6 → ℕ) ((permutation k).symm i)

theorem positively_ranked {k : Relative} {B : Interaction} (hB : Realizes k B) :
    DissipativeBounds.PositiveRanked B (rank k) := by
  have finite : ∀ i j, pattern k i j = 1 → rank k j < rank k i := by cases k <;> decide
  intro i j _ h
  exact finite i j ((realizesSign_exact _ _ (hB i j)).2.1.mp h)

theorem global_solution {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r z : State) (hz : ∀ i, 0 < z i) :
    ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ (∀ t ≥ 0, ∀ i, 0 < x t i) ∧
      ∀ y : ℝ → State, y 0 = z → Solution B r y → ∀ t ≥ 0, y t = x t := by
  obtain ⟨x,h0,hs,_⟩ := ProfileAFlowExistence.exists_ranked_solution B r z (rank k)
    (positively_ranked hB) (diagonal_negative hB) (fun i => (hz i).le)
  refine ⟨x,h0,hs,DissipativeBounds.solution_positive B r x hs (h0 ▸ hz),?_⟩
  intro y hy0 hy
  exact ProfileAFlowExistence.solution_unique B r hy hs (hy0.trans h0.symm)

def extract (D : Interaction) : ProfileAUVWExclusion.Parameters :=
  ⟨D 0 1, -D 0 4, D 0 5, -D 1 0, D 1 2, -D 2 3, D 2 5, D 3 2,
   D 3 4, D 4 0, -D 5 0, -D 5 3, -D 5 4, D 0 2, D 1 5⟩

theorem reconstruct (k : Relative) (D : Interaction) (hd : ∀ i, D i i = -1)
    (hs : ∀ i j, RealizesSign (display k i j) (D i j)) :
    ProfileAUVWExclusion.Positive (extract D) ∧ ProfileAUVWExclusion.matrix (extract D) = D := by
  constructor
  · cases k <;> constructor <;> dsimp [extract] <;> first
    | exact (hs _ _).2.1 (by decide)
    | exact neg_pos.mpr ((hs _ _).2.2 (by decide))
    | exact (neg_pos.mpr ((hs _ _).2.2 (by decide))).le
    | exact ((hs _ _).2.1 (by decide)).le
    | exact le_of_eq ((hs _ _).1 (by decide)).symm
    | exact neg_nonneg.mpr (le_of_eq ((hs _ _).1 (by decide)))
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [ProfileAUVWExclusion.matrix,extract]
    all_goals first | exact (hd _).symm | exact ((hs _ _).1 (by cases k <;> decide)).symm

def normalizedDisplay (k : Relative) (B : Interaction) (q : State) : Interaction :=
  fun i j => interaction B q (permutation k i) (permutation k j)

theorem normalized_signs {k : Relative} {B : Interaction} (hB : Realizes k B)
    (q : State) (hq : ∀ i, 0 < q i) (i j : Fin 6) :
    RealizesSign (display k i j) (normalizedDisplay k B q i j) := by
  rw [key_binding]
  have h := hB (permutation k i) (permutation k j)
  have s := interaction_signs B q (diagonal_negative hB) hq (permutation k i) (permutation k j)
  exact ⟨fun e => s.2.2.mpr (h.1 e),fun e => s.2.1.mpr (h.2.1 e),
    fun e => s.1.mpr (h.2.2 e)⟩

theorem normalized_representation {k : Relative} {B : Interaction} (hB : Realizes k B)
    (q : State) (hq : ∀ i, 0 < q i) :
    ProfileAUVWExclusion.Positive (extract (normalizedDisplay k B q)) ∧
      ProfileAUVWExclusion.matrix (extract (normalizedDisplay k B q)) = normalizedDisplay k B q := by
  apply reconstruct
  · intro i
    exact diagonal_minus_one B q (diagonal_negative hB) hq _
  · exact normalized_signs hB q hq

/-- The common local growth formula retains the species-dependent row speeds. -/
theorem original_growth {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q x : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) (i : Fin 6) :
    perCapita B r x (permutation k i) = speed B q (permutation k i) *
      ProfileAUVWExclusion.growth (extract (normalizedDisplay k B q)) (coordinates q x ∘ permutation k) i := by
  rw [← growth_fin_six, growth_normalization B r q x (diagonal_negative hB) hq heq,
    normalized_growth_affine, ProfileAUVWExclusion.growth_eq_perCapita]
  simp only [ProfileAUVWExclusion.intrinsic, (normalized_representation hB q hq).2,
    normalizedDisplay, Function.comp_apply, PositiveEquilibriumNormalization.growth,
    PositiveEquilibriumNormalization.intrinsic]
  rw [Equiv.sum_comp (permutation k) (fun j => interaction B q (permutation k i) j),
      Equiv.sum_comp (permutation k) (fun j => interaction B q (permutation k i) j * coordinates q x j)]

end
end Maths.SixSpeciesClassification.ProfileAUVWRealization
