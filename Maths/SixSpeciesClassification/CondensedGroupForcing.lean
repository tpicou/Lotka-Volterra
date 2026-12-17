import Maths.SixSpeciesClassification.CondensedReturnMixture

/-! A support is mandatory if, after deleting it, all remaining supports
can be peeled one at a time. At each step only the selected support has
to give a strict gain. The others can also be resident on that row. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)

def word : List Mask → Nat
  | [] => 0
  | s :: l => 2^s.val ||| word l

@[simp] theorem bit_word (l : List Mask) (s : Mask) :
    (word l).testBit s.val = true ↔ s ∈ l := by
  induction l with
  | nil => simp [word]
  | cons t l ih =>
    rw [word,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ih,List.mem_cons]
    simp [Fin.ext_iff,eq_comm]

def peel (d : Record) : List (Mask × Fin 6) → Bool
  | [] => true
  | (t,i) :: l =>
    ((!resident t i && d.high.testBit (64*i.val+t.val)) &&
      l.all (fun p => resident p.1 i || d.high.testBit (64*i.val+p.1.val))) && peel d l

def forces (d : Record) (s : Mask) (l : List (Mask × Fin 6)) : Bool :=
  (word (s :: l.map Prod.fst) == d.scope) && peel d l

variable {d : Record} {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State}

private theorem peel_empty (agree : d.agrees (positive σ B r)) (w : LocalMixture σ B r d)
    (l : List (Mask × Fin 6)) (ok : peel d l = true)
    (inside : ∀ t, 0 < w.w t → t ∈ l.map Prod.fst) : False := by
  induction l with
  | nil =>
    obtain ⟨t,ht⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos w.w
      (by rw [w.mass]; exact zero_lt_one)
    exact List.not_mem_nil (inside t ht)
  | cons head l ih =>
    obtain ⟨t,i⟩ := head
    simp only [peel,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      Bool.or_eq_true] at ok
    obtain ⟨⟨⟨absent,high⟩,rest⟩,tail⟩ := ok
    have gain := (agree t i absent).1 high
    have gone : ¬ 0 < w.w t := by
      intro ht
      obtain ⟨u,hu,loss⟩ := w.compensate t ht i gain
      rcases List.mem_cons.mp (inside u hu) with equal | later
      · change u = t at equal
        subst u
        exact gain.not_ge loss.le
      obtain ⟨p,hp,same⟩ := List.mem_map.mp later
      have sign := rest p hp
      rw [same] at sign
      cases hz : resident u i with
      | true => exact loss.ne (w.resident_zero u hu i hz)
      | false =>
        have bit := sign.resolve_left (fun h => Bool.false_ne_true (hz.symm.trans h))
        exact ((agree u i hz).1 bit).not_ge loss.le
    apply ih tail
    intro u hu
    rcases List.mem_cons.mp (inside u hu) with eq | later
    · change u = t at eq
      exact (gone (eq ▸ hu)).elim
    · exact later

theorem forced (agree : d.agrees (positive σ B r)) (s : Mask)
    (l : List (Mask × Fin 6)) (ok : forces d s l = true)
    (w : LocalMixture σ B r d) : 0 < w.w s := by
  obtain ⟨cover,valid⟩ := Bool.and_eq_true_iff.mp ok
  by_contra absent
  apply peel_empty agree w l valid
  intro t ht
  have mem : (word (s :: l.map Prod.fst)).testBit t.val = true := by
    rw [eq_of_beq cover]
    exact w.inside t ht
  exact (List.mem_cons.mp ((bit_word _ _).mp mem)).resolve_left fun h => absent (h ▸ ht)

end Maths.SixSpeciesClassification.CondensedReturns
