import Maths.SixSpeciesClassification.Hybrid.LastThreeQuartet
import Maths.SixSpeciesClassification.Hybrid.Trace414Real

/-! Translate local masks 17 and 25 to the three signed placements.
The rate flags are used only on absent species. A false positive
flag means nonpositive growth and includes the zero case. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
open Maths.Counterexample
open WallDriven (Label f absent)
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Move the bits from local labels to the original species numbers. -/
def image (p : Label) (s : Mask) : Mask :=
  Fin.ofNat 64 ((List.finRange 6).foldl
    (fun n i => if resident s i then n + 2 ^ (p i).val else n) 0)

def Placed (p : Label) : Prop :=
  ∀ (s : Mask) (i : Species), resident (image p s) (p i) = resident s i

theorem placements : Placed label212 ∧ Placed label680 ∧ Placed label682 := by
  unfold Placed
  decide +kernel

theorem example_images :
    [10,17,25].map (image label212) = [24,34,50] ∧
    [10,17,25].map (image label680) = [34,17,49] ∧
    [10,17,25].map (image label682) = [17,34,50] := by decide +kernel

abbrev face (p : Label) (s : Mask) : Face := maskFace (image p s).val

variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}

theorem mem_face (hp : Placed p) (s : Mask) (i : Species) :
    p i ∈ face p s ↔ resident s i = true := by
  rw [face,present_iff,hp s i]

theorem miss (hp : Placed p) (s : Mask) (i : Species) :
    p i ∉ face p s ↔ resident s i = false := by
  simp [mem_face hp]

theorem onto (hp : Placed p) (T : Face) : ∃ t : Mask, face p t = T := by
  have inj : Function.Injective (image p) := by
    intro a b e
    apply ProfileAStateSupport.maskFace_injective
    change maskFace a.val = maskFace b.val
    ext i
    rw [present_iff,present_iff,← hp a i,← hp b i,e]
  obtain ⟨s,hs⟩ := ProfileAStateSupport.maskFace_surjective T
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj s
  exact ⟨t,by rw [face,ht]; exact hs⟩

/-- Only the primaries needed for the new clauses are constrained.
Chosen is positive weight, never merely membership in the active graph. -/
structure Binds (B : Interaction) (r : State) (w : Face → ℝ) (v : Nat → Prop) : Prop where
  physical : ∀ s : Mask, v (Atom.physical s).code ↔ feasible B r (maskFace s.val)
  chosen : ∀ s : Mask, v (Atom.chosen s).code ↔ 0 < w (maskFace s.val)
  pos : ∀ (s : Mask) (i : Species), i ∉ maskFace s.val →
    (v (flag s i true).code ↔ 0 < rate B r (maskFace s.val) i)
  neg : ∀ (s : Mask) (i : Species), i ∉ maskFace s.val →
    (v (flag s i false).code ↔ rate B r (maskFace s.val) i < 0)

/-- The original weak-graph valuation reads all the rate and physical
slots. Give the previously unused chosen slots their weight semantics. -/
def base (B : Interaction) (r : State) (w : Face → ℝ) (a : Face → Prop) (n : Nat) : Prop :=
  match ProfileAUVWClauses.decode n with
  | .chosen s => 0 < w (maskFace s.val)
  | _ => Trace414.WeakReal.base B r a n

theorem base_binds (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (r : State) (w : Face → ℝ) (a : Face → Prop) : Binds B r w (base B r w a) := by
  constructor
  · intro s
    rw [base,ProfileAUVWClauses.decode_code]
    exact Trace414.WeakReal.physical B r a s
  · intro s
    rw [base,ProfileAUVWClauses.decode_code]
  · intro s i hi
    rw [base,ProfileAUVWClauses.decode_code]
    exact Trace414.WeakReal.rate_test B r a principal s i hi true
  · intro s i hi
    rw [base,ProfileAUVWClauses.decode_code]
    exact Trace414.WeakReal.rate_test B r a principal s i hi false

def physical (p : Label) (s : Mask) : Nat := (Atom.physical (image p s)).code
def chosen (p : Label) (s : Mask) : Nat := (Atom.chosen (image p s)).code
def sign (p : Label) (s : Mask) (i : Species) (positive : Bool) : Nat :=
  (flag (image p s) (p i) positive).code

/-- Exact conjunction required by the guard in the two rules. -/
def Guard (p : Label) (v : Nat → Prop) (W : Mask) : Prop :=
  v (physical p W) ∧ v (sign p W 5 true) ∧ (W = 25 → ¬ v (sign p W 1 true))

theorem pivot (hp : Placed p) (h : Binds B r w v) {W : Mask}
    (hw : W = 17 ∨ W = 25) (ok : v (physical p W)) : Pivot p B r (face p W) := by
  refine ⟨(h.physical _).mp ok,?_,?_,?_,?_,?_⟩
  all_goals
    rcases hw with rfl | rfl
    all_goals first | exact (mem_face hp _ _).mpr (by decide) | exact (miss hp _ _).mpr (by decide)

theorem guard_iff (hp : Placed p) (h : Binds B r w v) {W : Mask}
    (hw : W = 17 ∨ W = 25) : Guard p v W ↔ Anchor p B r (face p W) := by
  constructor
  · rintro ⟨ok,rise,fall⟩
    have u := pivot hp h hw ok
    refine ⟨u.phys,u.w0,u.w1,u.w2,u.w4,u.w5,?_,(h.pos _ _ u.w5).mp rise⟩
    rcases hw with rfl | rfl
    · exact Or.inl ((miss hp _ _).mpr (by decide))
    · exact Or.inr (le_of_not_gt fun pos => fall rfl ((h.pos _ _ u.w1).mpr pos))
  · intro anchor
    refine ⟨(h.physical _).mpr anchor.phys,(h.pos _ _ anchor.w5).mpr anchor.rise,?_⟩
    rintro rfl hit
    have yes := (mem_face hp 25 3).mpr (by decide)
    exact ((h.pos _ _ anchor.w1).mp hit).not_ge (anchor.fall.resolve_left fun no => no yes)

theorem intrinsic_iff (hp : Placed p) (row : Rows p B) (h : Binds B r w v) :
    ¬ v (sign p 0 5 true) ↔ r (p 5) ≤ 0 := by
  have e5 := (miss hp 0 5).mpr (by decide)
  have eq : f p B r (face p 0) 5 = r (p 5) := by
    rw [five row r _,absent _ 2 ((miss hp 0 2).mpr (by decide)),
      absent _ 4 ((miss hp 0 4).mpr (by decide)),absent _ 5 e5]
    ring
  have pos : v (sign p 0 5 true) ↔ 0 < f p B r (face p 0) 5 := h.pos _ _ e5
  rw [pos,eq,not_lt]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``placements,``example_images,``mem_face,``miss,``onto,``base_binds,
      ``pivot,``guard_iff,``intrinsic_iff] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
