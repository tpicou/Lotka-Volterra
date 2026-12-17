import Maths.SixSpeciesClassification.Hybrid.LastThreeCore
import Maths.SixSpeciesClassification.Hybrid.WallSecant

/-! Interpret the driver requests on the actual nonnegative face law. The same
law and absent-species signs will also interpret the secant requests. -/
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

theorem placed : Placed WallDriven.label532 ∧ Placed WallDriven.label208 := by
  unfold Placed
  decide +kernel

def included (s : Mask) : Bool :=
  (resident s 1 && !resident s 4 && !resident s 5) ||
  (!resident s 0 && resident s 4 && !resident s 5)

def targets := candidates included [0,4,5]

theorem target_count : targets.length = 60 := by decide +kernel

theorem nonnegative (hp : Placed p) (h : Binds B r w v)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    {inside : Mask → Bool} {axes : List Species}
    (no : ¬ ∃ z ∈ candidates inside axes, Loss p v z)
    {s : Mask} (out : inside s = false) (mass : 0 < w (face p s))
    {i : Species} (axis : i ∈ axes) : 0 ≤ f p B r (face p s) i := by
  by_cases mem : p i ∈ face p s
  · exact (WallDriven.resident pp _ _ mem).ge
  · exact le_of_not_gt fun neg => no (loss_of_negative hp h out axis mass ⟨mem,neg⟩)

theorem cover (hp : Placed p) (h : Binds B r w v)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (no : ¬ ∃ z ∈ targets, Loss p v z) (T : Face) (mass : 0 < w T) :
    WallDriven.Covered p B r T := by
  obtain ⟨s,rfl⟩ := onto hp T
  cases eq : included s
  · exact Or.inr (Or.inr ⟨nonnegative hp h pp no eq mass (by decide),
      nonnegative hp h pp no eq mass (by decide),nonnegative hp h pp no eq mass (by decide)⟩)
  · simp only [included,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at eq
    rcases eq with ⟨⟨i,j⟩,k⟩ | ⟨⟨i,j⟩,k⟩
    · exact Or.inl ⟨(mem_face hp _ _).mpr i,(miss hp _ _).mpr j,(miss hp _ _).mpr k⟩
    · exact Or.inr (Or.inl ⟨(miss hp _ _).mpr i,(mem_face hp _ _).mpr j,(miss hp _ _).mpr k⟩)

def anchors : List Mask := [17,21,25,29]
def comparisons : List Mask := [2,6,10,14]

theorem anchor_bits : ∀ s ∈ anchors, resident s 0 = true ∧ resident s 4 = true ∧
    resident s 1 = false ∧ resident s 5 = false := by decide +kernel
theorem comparison_bits : ∀ s ∈ comparisons, resident s 1 = true ∧ resident s 0 = false ∧
    resident s 4 = false ∧ resident s 5 = false := by decide +kernel

def trigger (p : Label) (first : Nat) (s t : Mask) : List Literal :=
  (chosen p s,false) :: ((if resident s 3 then [(sign p s 1 true,true)] else []) ++
    [(sign p s 5 true,false),(physical p t,false),(sign p t 4 true,true),
      (sign p 0 5 true,true),(first,true)])

theorem request (hp : Placed p) (h : Binds B r w v) (rows : WallDriven.Rows p B)
    (diag : ∀ i, B i i < 0) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (sl : Slots p first targets v)
    {s t : Mask} (hs : s ∈ anchors) (ht : t ∈ comparisons) :
    Sat v (trigger p first s t) := by
  obtain ⟨a,b,c,d⟩ := anchor_bits s hs
  obtain ⟨i,j,k,l⟩ := comparison_bits t ht
  have c' := (miss hp s 1).mpr c
  have d' := (miss hp s 5).mpr d
  have k' := (miss hp t 4).mpr k
  have e := (miss hp 0 5).mpr (by decide)
  have zero : f p B r (face p 0) 5 = r (p 5) := by
    rw [WallDriven.five rows r _ e,WallDriven.absent _ 4 ((miss hp 0 4).mpr (by decide))]
    ring
  have get (mass : v (chosen p s)) (fall : resident s 3 = true → ¬ v (sign p s 1 true))
      (rise : v (sign p s 5 true)) (feas : v (physical p t))
      (low : ¬ v (sign p t 4 true)) (init : ¬ v (sign p 0 5 true)) : v first := by
    apply sl.req.mpr
    by_contra no
    have comp : p 3 ∉ face p s ∨ f p B r (face p s) 1 ≤ 0 := by
      by_cases inS : p 3 ∈ face p s
      · exact Or.inr (le_of_not_gt fun pos => fall ((mem_face hp s 3).mp inS)
          ((h.pos _ _ c').mpr pos))
      · exact Or.inl inS
    have hz : r (p 5) ≤ 0 := by
      rw [← zero]
      exact le_of_not_gt fun pos => init ((h.pos _ _ e).mpr pos)
    exact WallDriven.not_saturated rows diag pp w law.nn law.physical (cover hp h pp no)
      (face p t) (face p s) ((mem_face hp _ _).mpr i) ((miss hp _ _).mpr j) k'
      ((miss hp _ _).mpr l) ((h.physical _).mp feas)
      (le_of_not_gt fun pos => low ((h.pos _ _ k').mpr pos)) ((h.chosen _).mp mass)
      ((mem_face hp _ _).mpr a) ((mem_face hp _ _).mpr b) c' d' comp
      ((h.pos _ _ d').mp rise) hz law.mean
  unfold trigger
  split <;> simp only [List.nil_append,List.cons_append,sat_cons,negative,positive,sat_nil,or_false]
  · rename_i h3
    by_contra! bad
    exact bad.2.2.2.2.2.2 (get bad.1 (fun _ => bad.2.1) bad.2.2.1 bad.2.2.2.1
      bad.2.2.2.2.1 bad.2.2.2.2.2.1)
  · rename_i h3
    by_contra! bad
    exact bad.2.2.2.2.2 (get bad.1 (fun t => (h3 t).elim) bad.2.1 bad.2.2.1
      bad.2.2.2.1 bad.2.2.2.2.1)

def driven (p : Label) (first : Nat) : Clauses :=
  anchors.flatMap (fun s => comparisons.map (trigger p first s)) ++ helpers p first targets

theorem driven_sound (hp : Placed p) (h : Binds B r w v) (rows : WallDriven.Rows p B)
    (diag : ∀ i, B i i < 0) (pp : PrincipalGrowth.PrincipalPositive 6 (-B))
    (law : WeightedFaces B r w) (sl : Slots p first targets v) :
    All v (driven p first) := by
  intro c hc
  rcases List.mem_append.mp hc with ht | ha
  · obtain ⟨s,hs,ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp ht
    exact request hp h rows diag pp law sl hs ht'
  · exact helpers_sound sl c ha

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``placed, ``target_count, ``nonnegative, ``cover, ``anchor_bits, ``comparison_bits, ``request, ``driven_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Driver
