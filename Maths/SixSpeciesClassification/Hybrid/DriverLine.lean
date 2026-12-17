import Maths.SixSpeciesClassification.Hybrid.DriverRequests

/-! The four line flags have separate witnesses. Only the fourth flag
requires positive weight. Formal supports alone suffice for the sign flags. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Driver
open Maths.Counterexample
open WallDriven (Label f)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWClauses (faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false
variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v : Nat → Prop}
  {first : Nat}

def onLine (s : Mask) : Bool := !resident s 0 && !resident s 5 && resident s 4

theorem onLine_iff (hp : Placed p) (s : Mask) :
    onLine s = true ↔ WallSecant.OnLine p (face p s) := by
  simp [onLine,WallSecant.OnLine,mem_face hp,and_assoc]

def inOrder (p : Label) : List Mask := faces.map (image p.symm)

def witnesses (p : Label) : List Mask := (inOrder p).filter onLine

def outside (p : Label) : List (Mask × Species) :=
  ((inOrder p).filter fun t => !onLine t).flatMap fun t =>
    (([0,5] : List Species).filter fun i => !resident t i).map fun i => (t,i)

def Complete (p : Label) : Prop := ∀ z ∈ candidates onLine [0,5], z ∈ outside p

theorem complete : Complete WallDriven.label532 ∧ Complete WallDriven.label208 := by
  have ofCheck (q : Label) (ok : (candidates onLine [0,5]).all (outside q).contains = true) :
      Complete q := fun z hz => List.contains_iff_mem.mp (List.all_eq_true.mp ok z hz)
  exact ⟨ofCheck _ (by decide +kernel),ofCheck _ (by decide +kernel)⟩

def flags (p : Label) (B : Interaction) (r : State) (w : Face → ℝ) (i : Nat) : Prop :=
  ∃ T : Face, WallSecant.OnLine p T ∧
    match i with
    | 0 => 0 < f p B r T 0 ∧ 0 < f p B r T 5
    | 1 => f p B r T 0 < 0 ∧ 0 ≤ f p B r T 5
    | 2 => 0 ≤ f p B r T 0 ∧ f p B r T 5 < 0
    | _ => 0 < w T

structure LineSlots (p : Label) (B : Interaction) (r : State) (w : Face → ℝ)
    (first : Nat) (v : Nat → Prop) : Prop where
  flag : ∀ i < 4, v (first + i) ↔ flags p B r w i
  bad : ∀ j : Fin (outside p).length,
    v (first + 3 + 1 + j.val) ↔ Loss p v ((outside p).get j)

theorem extendLine (p : Label) (B : Interaction) (r : State) (w : Face → ℝ)
    (first : Nat) (v : Nat → Prop) (large : 960 < first) :
    ∃ u, (∀ n < first, u n ↔ v n) ∧ LineSlots p B r w first u := by
  obtain ⟨a,keep,sl⟩ := extend p (first+3) (outside p) v (by omega)
  let u := fun n => if first ≤ n ∧ n < first+4 then flags p B r w (n-first) else a n
  have same : ∀ n < first, u n ↔ v n := by
    intro n hn
    simpa only [u,ite_eq_right (show ¬ (first ≤ n ∧ n < first+4) by omega)] using
      keep n (by omega)
  refine ⟨u,same,?_,?_⟩
  · intro i hi
    simp only [u,ite_eq_left (show first ≤ first+i ∧ first+i < first+4 by omega),
      Nat.add_sub_cancel_left]
  · intro j
    rw [loss_iff p (v := a) (u := u) (fun n hn => (same n (by omega)).trans
      (keep n (by omega)).symm)]
    simpa only [u,ite_eq_right (show ¬ (first ≤ first+3+1+j.val ∧ first+3+1+j.val < first+4)
      by omega)] using sl.slot j

def probes (p : Label) (first : Nat) (s : Mask) : Clauses :=
  [[(sign p s 0 true,false),(sign p s 5 true,false),(first,true)],
   [(sign p s 0 false,false),(sign p s 5 false,true),(first+1,true)],
   [(sign p s 5 false,false),(sign p s 0 false,true),(first+2,true)],
   [(chosen p s,false),(first+3,true)]]

theorem probes_sound (hp : Placed p) (h : Binds B r w v)
    (sl : LineSlots p B r w first v) {s : Mask} (hs : s ∈ witnesses p) :
    All v (probes p first s) := by
  have hs' : onLine s = true := by
    simp only [witnesses,List.mem_filter] at hs
    exact hs.2
  have onL := (onLine_iff hp s).mp hs'
  intro c hc
  change Sat v c
  simp only [probes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals simp only [sat_cons,negative,positive,sat_nil,or_false]
  · by_contra! bad
    exact bad.2.2 ((sl.flag 0 (by decide)).mpr ⟨face p s,onL,
      (h.pos _ _ onL.1).mp bad.1,(h.pos _ _ onL.2.1).mp bad.2.1⟩)
  · by_contra! bad
    exact bad.2.2 ((sl.flag 1 (by decide)).mpr ⟨face p s,onL,
      (h.neg _ _ onL.1).mp bad.1,le_of_not_gt fun x => bad.2.1 ((h.neg _ _ onL.2.1).mpr x)⟩)
  · by_contra! bad
    exact bad.2.2 ((sl.flag 2 (by decide)).mpr ⟨face p s,onL,
      le_of_not_gt (fun x => bad.2.1 ((h.neg _ _ onL.1).mpr x)),(h.neg _ _ onL.2.1).mp bad.1⟩)
  · by_contra! bad
    exact bad.2 ((sl.flag 3 (by decide)).mpr ⟨face p s,onL,(h.chosen _).mp bad.1⟩)

theorem line_loss (hp : Placed p) (hc : Complete p) (h : Binds B r w v) (rows : WallDriven.Rows p B)
    (diag : ∀ i, B i i < 0) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (sl : LineSlots p B r w first v)
    (a : v first) (b : v (first+1)) (c : v (first+2)) (d : v (first+3)) :
    ∃ z ∈ outside p, Loss p v z := by
  obtain ⟨U,hu,hu0,hu5⟩ := (sl.flag 0 (by decide)).mp a
  obtain ⟨X,hx,hx0,hx5⟩ := (sl.flag 1 (by decide)).mp b
  obtain ⟨Y,hy,hy0,hy5⟩ := (sl.flag 2 (by decide)).mp c
  obtain ⟨W,hw,mass⟩ := (sl.flag 3 (by decide)).mp d
  by_contra bad
  have no : ¬ ∃ z ∈ candidates onLine [0,5], Loss p v z := by
    rintro ⟨z,hz,hL⟩
    exact bad ⟨z,hc z hz,hL⟩
  apply WallSecant.not_saturated rows diag pp w law.nn U X Y W hu hu0 hu5 hx hx0 hx5
    hy hy0 hy5 hw mass _ law.mean
  intro T pos off
  obtain ⟨s,rfl⟩ := onto hp T
  have out := Bool.eq_false_iff.mpr (mt (onLine_iff hp s).mp off)
  exact ⟨nonnegative hp h pp no out pos (by decide),nonnegative hp h pp no out pos (by decide)⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``onLine_iff, ``complete, ``extendLine, ``probes_sound, ``line_loss] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Driver
