import Maths.SixSpeciesClassification.Hybrid.LastThreeSigns

/-! The two guarded rules use the same convention for an auxiliary
request followed by one slot for every possible outside loss. Filling
those slots leaves the entire earlier valuation unchanged. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
open Maths.Counterexample
open WallDriven (Label)
open ProfileAUVWMixtures (Mask)
open ProfileAUVWClauses (Atom flag)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {p : Label} {B : Interaction} {r : State} {w : Face → ℝ} {v u : Nat → Prop}
  {first : Nat} {xs : List (Mask × Species)}

theorem primary_bounds :
    (∀ s : Mask, (Atom.physical s).code ≤ 960) ∧
    (∀ s : Mask, (Atom.chosen s).code ≤ 960) ∧
    (∀ (s : Mask) (i : Species) (b : Bool), (flag s i b).code ≤ 960) := by decide +kernel

theorem Binds.of_agree (h : Binds B r w v) (same : ∀ n ≤ 960, u n ↔ v n) :
    Binds B r w u :=
  ⟨fun s => (same _ (primary_bounds.1 s)).trans (h.physical s),
   fun s => (same _ (primary_bounds.2.1 s)).trans (h.chosen s),
   fun s i hi => (same _ (primary_bounds.2.2 s i true)).trans (h.pos s i hi),
   fun s i hi => (same _ (primary_bounds.2.2 s i false)).trans (h.neg s i hi)⟩

def guarded (p : Label) (W : Mask) (rest : List Literal) : List Literal :=
  (physical p W,false) :: (sign p W 5 true,false) ::
    (if W = 25 then (sign p W 1 true,true) :: rest else rest)

theorem guarded_sat {W : Mask} {rest : List Literal}
    (ok : Guard p v W → Sat v rest) : Sat v (guarded p W rest) := by
  simp only [guarded,sat_cons,negative]
  by_cases phys : v (physical p W)
  · by_cases rise : v (sign p W 5 true)
    · refine Or.inr (Or.inr ?_)
      split
      · rw [sat_cons,positive]
        by_cases high : v (sign p W 1 true)
        · exact Or.inl high
        · exact Or.inr (ok ⟨phys,rise,fun _ => high⟩)
      · rename_i ne
        exact ok ⟨phys,rise,fun e => (ne e).elim⟩
    · exact Or.inr (Or.inl rise)
  · exact Or.inl phys

structure Slots (p : Label) (first : Nat) (xs : List (Mask × Species)) (v : Nat → Prop) :
    Prop where
  req : v first ↔ ∃ z ∈ xs, Loss p v z
  slot : ∀ j : Fin xs.length, v (first + 1 + j.val) ↔ Loss p v (xs.get j)

theorem loss_iff (p : Label) (same : ∀ n ≤ 960, u n ↔ v n) (z : Mask × Species) :
    Loss p u z ↔ Loss p v z :=
  and_congr (same _ (primary_bounds.2.1 (image p z.1)))
    (same _ (primary_bounds.2.2 (image p z.1) (p z.2) false))

theorem requested_iff (p : Label) (same : ∀ n ≤ 960, u n ↔ v n) :
    (∃ z ∈ xs, Loss p u z) ↔ ∃ z ∈ xs, Loss p v z := by
  simp_rw [loss_iff p same]

theorem Slots.of_agree (h : Slots p first xs v) (large : 960 < first)
    (same : ∀ n ≤ first + xs.length, u n ↔ v n) : Slots p first xs u := by
  have low : ∀ n ≤ 960, u n ↔ v n := fun n hn => same n (by omega)
  exact ⟨(same first (by omega)).trans (h.req.trans (requested_iff p low).symm),
    fun j => (same _ (by omega)).trans ((h.slot j).trans (loss_iff p low _).symm)⟩

theorem extend (p : Label) (first : Nat) (xs : List (Mask × Species)) (v : Nat → Prop)
    (large : 960 < first) : ∃ u, (∀ n < first, u n ↔ v n) ∧ Slots p first xs u := by
  let u : Nat → Prop := fun n =>
    if n < first then v n
    else if n = first then ∃ z ∈ xs, Loss p v z
    else ∃ j : Fin xs.length, n = first + 1 + j.val ∧ Loss p v (xs.get j)
  have keep : ∀ n < first, u n ↔ v n := by
    intro n hn
    simp [u,hn]
  have low : ∀ n ≤ 960, u n ↔ v n := fun n hn => keep n (lt_of_le_of_lt hn large)
  refine ⟨u,keep,?_,?_⟩
  · rw [requested_iff p low]
    simp [u]
  · intro j
    rw [loss_iff p low]
    have ge : ¬ first + 1 + j.val < first := by omega
    have ne : first + 1 + j.val ≠ first := by omega
    simp only [u,ge,ne,ite_false]
    constructor
    · rintro ⟨k,e,hk⟩
      have eq : j = k := Fin.ext (Nat.add_left_cancel e)
      exact eq.symm ▸ hk
    · exact fun hj => ⟨j,rfl,hj⟩

/-- Two implications per slot, then a disjunction over those slots.
All identifiers use one-based DIMACS numbering. -/
def helpers (p : Label) (first : Nat) (xs : List (Mask × Species)) : Clauses :=
  (List.finRange xs.length).flatMap (fun j =>
    [[(first + 1 + j.val,false),(chosen p (xs.get j).1,true)],
     [(first + 1 + j.val,false),(sign p (xs.get j).1 (xs.get j).2 false,true)]]) ++
  [[(first,false)] ++ (List.finRange xs.length).map fun j => (first + 1 + j.val,true)]

theorem helpers_sound (h : Slots p first xs v) : All v (helpers p first xs) := by
  intro c hc
  change Sat v c
  rcases List.mem_append.mp hc with early | last
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp early
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    by_cases live : v (first + 1 + j.val)
    · have hit := (h.slot j).mp live
      rcases hj with rfl | rfl
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr (Or.inl hit.1)))
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr (Or.inl hit.2)))
    · rcases hj with rfl | rfl <;> exact (sat_cons _ _).mpr (Or.inl live)
  · obtain rfl := List.mem_singleton.mp last
    by_cases live : v first
    · obtain ⟨z,hz,loss⟩ := h.req.mp live
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hz
      exact (sat_cons _ _).mpr (Or.inr ⟨(first + 1 + j.val,true),
        List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,(h.slot j).mpr loss⟩)
    · exact (sat_cons _ _).mpr (Or.inl live)

theorem helpers_length (p : Label) (first : Nat) (xs : List (Mask × Species)) :
    (helpers p first xs).length = xs.length * 2 + 1 := by
  simp [helpers,List.length_flatMap]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``primary_bounds,``Binds.of_agree,``guarded_sat,``Slots.of_agree,``extend,
      ``helpers_sound,``helpers_length] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks
