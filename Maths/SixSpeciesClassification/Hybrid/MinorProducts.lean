import Maths.SixSpeciesClassification.Hybrid.MinorLinks

/-! The auxiliary variables for products are conjunctions of two
lower-numbered atoms. Here 0 alone is reserved for False. In particular
1 may be the first invasion atom. Either factor can be identically
false when a weak minor has only one possible strict sign. -/
namespace Maths.SixSpeciesClassification.Hybrid.MinorProducts
open AveragedFamilyClauses (Literal holds)
noncomputable section

structure Database where
  first : Nat
  get : Nat → Nat × Nat
  lower : ∀ w, (get w).1 < first ∧ (get w).2 < first

def database (first : Nat) (positive : 0 < first) (raw : Nat → Nat × Nat) : Database where
  first := first
  get w := ((raw w).1 % first, (raw w).2 % first)
  lower _ := ⟨Nat.mod_lt _ positive, Nat.mod_lt _ positive⟩

def atom (v : Nat → Prop) (id : Nat) : Prop := id ≠ 0 ∧ v id

def Binds (d : Database) (v : Nat → Prop) : Prop :=
  ∀ w, d.first ≤ w → (v w ↔ atom v (d.get w).1 ∧ atom v (d.get w).2)

def extend (d : Database) (base : Nat → Prop) (id : Nat) : Prop :=
  if id < d.first then base id else atom base (d.get id).1 ∧ atom base (d.get id).2

theorem below (d : Database) (base : Nat → Prop) (id : Nat) (h : id < d.first) :
    extend d base id ↔ base id := by
  rw [extend,ite_eq_left h]

theorem binds_extend (d : Database) (base : Nat → Prop) : Binds d (extend d base) := by
  intro w hw
  rw [extend,ite_eq_right (not_lt.mpr hw)]
  simp only [atom,below d base _ (d.lower w).1,below d base _ (d.lower w).2]

def Satisfied (v : Nat → Prop) (c : List Literal) : Prop :=
  ∃ l ∈ c, holds v l

def taut : List Literal := [(1,true),(1,false)]

def forward (w id : Nat) : List Literal :=
  if id = 0 then [(w,false)] else [(w,false),(id,true)]

/-- Sides 0 and 1 are implications from the product to its factors.
Side 2 is the reverse implication. Invalid requests and a reverse
implication with a zero factor generate a tautology. -/
def clause (d : Database) (w : Nat) (side : Fin 3) : List Literal :=
  if w < d.first then taut else
  let a := (d.get w).1
  let b := (d.get w).2
  if side = 0 then forward w a else if side = 1 then forward w b
  else if a = 0 ∨ b = 0 then taut else [(w,true),(a,false),(b,false)]

theorem taut_sound (v : Nat → Prop) : Satisfied v taut := by
  by_cases h : v 1
  · exact ⟨(1,true),by simp [taut],h⟩
  · exact ⟨(1,false),by simp [taut],h⟩

theorem forward_sound {v : Nat → Prop} {w id : Nat} (yes : v w → atom v id) :
    Satisfied v (forward w id) := by
  by_cases h : v w
  · have a := yes h
    exact ⟨(id,true),by simp [forward,a.1],a.2⟩
  · exact ⟨(w,false),by unfold forward; split <;> simp,h⟩

theorem clause_sound {d : Database} {v : Nat → Prop} (bound : Binds d v)
    (w : Nat) (side : Fin 3) : Satisfied v (clause d w side) := by
  by_cases small : w < d.first
  · rw [clause,ite_eq_left small]
    exact taut_sound v
  have h := bound w (le_of_not_gt small)
  rw [clause,ite_eq_right small]
  dsimp only
  split_ifs with left right disabled
  · exact forward_sound (fun hw => (h.mp hw).1)
  · exact forward_sound (fun hw => (h.mp hw).2)
  · exact taut_sound v
  · by_cases a : v (d.get w).1
    · by_cases b : v (d.get w).2
      · exact ⟨(w,true),by simp,h.mpr ⟨⟨(not_or.mp disabled).1,a⟩,⟨(not_or.mp disabled).2,b⟩⟩⟩
      · exact ⟨((d.get w).2,false),by simp,b⟩
    · exact ⟨((d.get w).1,false),by simp,a⟩

abbrev Ref := Nat × Nat × Fin 3

def rows (d : Database) (refs : List Ref) : List (Nat × List Literal) :=
  refs.map fun r => (r.1,clause d r.2.1 r.2.2)

theorem rows_sound {d : Database} {v : Nat → Prop} (bound : Binds d v)
    (refs : List Ref) : ∀ r ∈ rows d refs, Satisfied v r.2 := by
  intro r hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  exact clause_sound bound p.2.1 p.2.2

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``binds_extend, ``clause_sound, ``rows_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.MinorProducts
