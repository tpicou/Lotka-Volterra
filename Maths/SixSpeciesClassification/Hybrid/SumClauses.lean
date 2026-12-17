import Maths.SixSpeciesClassification.Hybrid.MinorProducts

/-! A checked implication for a vanishing sum of seven real products.
Given one strictly signed term, at least one other term has the opposite
strict sign. Neither strict sign has to hold at a zero. -/
namespace Maths.SixSpeciesClassification.Hybrid.SumClauses
open AveragedFamilyClauses (Literal)
open MinorProducts (Database Binds Satisfied)
open MinorSigns (strict)
noncomputable section

/-- Factor codes are local. Codes 0 and 1 are False and True, while
code n+2 refers to DIMACS n. This preserves the first atom. -/
def read (v : Nat → Prop) : Nat → Prop
  | 0 => False
  | 1 => True
  | n+2 => MinorProducts.atom v n

/-- A single variable can witness a product with a constant true
factor or a conjunction recorded in the product database. -/
def witness (d : Database) (x y w : Nat) : Bool :=
  decide (w ≠ 0 ∧ ((x = 1 ∧ y = w+2) ∨ (y = 1 ∧ x = w+2) ∨
    (d.first ≤ w ∧ x = (d.get w).1 + 2 ∧ y = (d.get w).2 + 2)))

theorem witness_sound {d : Database} {v : Nat → Prop} (bound : Binds d v)
    {x y w : Nat} (ok : witness d x y w = true) :
    v w ↔ read v x ∧ read v y := by
  obtain ⟨ne,ways⟩ := of_decide_eq_true ok
  rcases ways with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨le,rfl,rfl⟩
  · simp [read,MinorProducts.atom,ne]
  · simp [read,MinorProducts.atom,ne]
  · exact bound w le

def needs (d : Database) (c : List Literal) (x y : Nat) : Bool :=
  decide (x = 0) || decide (y = 0) || c.any fun l => l.2 && witness d x y l.1

theorem needs_sound {d : Database} {v : Nat → Prop} (bound : Binds d v)
    {c : List Literal} {x y : Nat} (ok : needs d c x y = true)
    (hx : read v x) (hy : read v y) : Satisfied v c := by
  simp only [needs,Bool.or_eq_true_iff,decide_eq_true_eq,List.any_eq_true,
    Bool.and_eq_true] at ok
  rcases ok with (rfl|rfl) | ⟨⟨w,b⟩,mem,hb,hw⟩
  · exact False.elim hx
  · exact False.elim hy
  · change b = true at hb
    subst b
    exact ⟨(w,true),mem,(witness_sound bound hw).mpr ⟨hx,hy⟩⟩

structure Factors where
  left : Fin 7 → Bool → Nat
  right : Fin 7 → Bool → Nat

def Accurate (f : Factors) (v : Nat → Prop) (X Y : Fin 7 → ℝ) : Prop :=
  (∀ i b, read v (f.left i b) ↔ strict (X i) b) ∧
  (∀ i b, read v (f.right i b) ↔ strict (Y i) b)

def covers (d : Database) (f : Factors) (c : List Literal) (i : Fin 7) (neg : Bool) : Bool :=
  needs d c (f.left i false) (f.right i neg) &&
  needs d c (f.left i true) (f.right i (!neg))

theorem product (x y : ℝ) (neg : Bool) :
    strict (x*y) neg ↔
      (strict x false ∧ strict y neg) ∨ (strict x true ∧ strict y (!neg)) := by
  cases neg
  · exact mul_pos_iff
  · exact mul_neg_iff

theorem opposite {z : Fin 7 → ℝ} (total : ∑ i, z i = 0) (i : Fin 7)
    (b : Bool) (sign : strict (z i) b) : ∃ j, j ≠ i ∧ strict (z j) (!b) := by
  by_contra no
  cases b
  · have nn (j : Fin 7) : 0 ≤ z j := by
      by_cases eq : j = i
      · subst j
        exact (show 0 < z i from sign).le
      · exact le_of_not_gt fun h => no ⟨j,eq,h⟩
    exact (Finset.sum_pos' (s := Finset.univ) (fun j _ => nn j)
      ⟨i,Finset.mem_univ i,sign⟩).ne' total
  · have nn (j : Fin 7) : 0 ≤ -z j := by
      rw [neg_nonneg]
      by_cases eq : j = i
      · subst j
        exact (show z i < 0 from sign).le
      · exact le_of_not_gt fun h => no ⟨j,eq,h⟩
    have h := Finset.sum_pos' (s := Finset.univ) (fun j _ => nn j)
      ⟨i,Finset.mem_univ i,neg_pos.mpr sign⟩
    rw [Finset.sum_neg_distrib,total,neg_zero] at h
    exact lt_irrefl _ h

def accepts (d : Database) (f : Factors) (i : Fin 7) (neg left : Bool)
    (w : Nat) (c : List Literal) : Bool :=
  c.contains (w,false) &&
  witness d (f.left i left) (f.right i (if left then !neg else neg)) w &&
  (List.finRange 7).all fun j => decide (j = i) || covers d f c j (!neg)

theorem sound {d : Database} {v : Nat → Prop} (bound : Binds d v)
    {f : Factors} {X Y : Fin 7 → ℝ} (values : Accurate f v X Y)
    (total : ∑ i, X i * Y i = 0)
    {i : Fin 7} {neg left : Bool} {w : Nat} {c : List Literal}
    (ok : accepts d f i neg left w c = true) : Satisfied v c := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true_iff,List.all_eq_true,
    List.mem_finRange,true_implies,decide_eq_true_eq] at ok
  obtain ⟨⟨marked,matchW⟩,rest⟩ := ok
  by_cases hw : v w
  · obtain ⟨x,y⟩ := (witness_sound bound matchW).mp hw
    have trigger : strict (X i * Y i) neg := by
      rw [product]
      cases left
      · exact Or.inl ⟨(values.1 _ _).mp x,(values.2 _ _).mp y⟩
      · exact Or.inr ⟨(values.1 _ _).mp x,(values.2 _ _).mp y⟩
    obtain ⟨j,ne,sign⟩ := opposite total i neg trigger
    have covered := (rest j).resolve_left ne
    rw [covers,Bool.and_eq_true] at covered
    rcases (product _ _ _).mp sign with ⟨x',y'⟩|⟨x',y'⟩
    · exact needs_sound bound covered.1 ((values.1 _ _).mpr x') ((values.2 _ _).mpr y')
    · exact needs_sound bound covered.2 ((values.1 _ _).mpr x') ((values.2 _ _).mpr y')
  · exact ⟨(w,false),List.contains_iff_mem.mp marked,hw⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``witness_sound, ``needs_sound, ``product, ``opposite, ``sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.SumClauses
