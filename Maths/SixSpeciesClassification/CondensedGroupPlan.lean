import Maths.SixSpeciesClassification.CondensedGroupForcing
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A short ring of groups and certificates for the supports that must
have positive mass in any saturated mixture on the given record. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAUVWMixtures

structure Plan (n : Nat) where
  cycle : Nat
  assign : Nat
  vertices : List Mask
  leaders : Nat
  anchor : Fin n
  orders : List (List (Mask × Fin 6))

namespace Plan
variable {n : Nat} [NeZero n] (p : Plan n)

def row (t : Fin n) : Fin 6 := Fin.ofNat 6 ((p.cycle >>> (3*t.val)) % 8)
def group (s : Mask) : Fin n := Fin.ofNat n ((p.assign >>> (2*s.val)) % 4)
def leader (t : Fin n) : Mask := Fin.ofNat 64 ((p.leaders >>> (6*t.val)) % 64)
def order (t : Fin n) := p.orders[t.val]?.getD []

def high (d : Record) (s : Mask) (i : Fin 6) := d.high.testBit (64*i.val+s.val)

def others (t : Fin n) (k : Fin 6) : Bool :=
  k == p.row t || k == p.row (finRotate n t) ||
  p.vertices.all (fun s => p.group s != t || resident s k) ||
  (resident (p.leader p.anchor) k &&
    p.vertices.all (fun s => p.group s == t || resident s k))

def valid (d : Record) : Bool :=
  word p.vertices == d.scope &&
  p.vertices.all (fun s => !resident s (p.row (p.group s)) &&
    (resident s (p.row (finRotate n (p.group s))) || high d s (p.row (finRotate n (p.group s))))) &&
  (List.finRange n).all fun t =>
    let s := p.leader t
    let j := p.row (finRotate n t)
    (List.finRange n).all (fun u => p.row t != p.row u || t == u) &&
      t != finRotate n t && p.group s == t && !resident s j && high d s j &&
      forces d s (p.order t) && (List.finRange 6).all (p.others t)

structure Checked (d : Record) : Prop where
  inj : Function.Injective p.row
  moves : ∀ t, t ≠ finRotate n t
  source : ∀ t s, p.group s = t → d.contains s → resident s (p.row t) = false
  target : ∀ t s, p.group s = t → d.contains s →
    resident s (p.row (finRotate n t)) = true ∨ high d s (p.row (finRotate n t)) = true
  leaders : ∀ t, p.group (p.leader t) = t ∧
    resident (p.leader t) (p.row (finRotate n t)) = false ∧
    high d (p.leader t) (p.row (finRotate n t)) = true ∧
    forces d (p.leader t) (p.order t) = true
  rest : ∀ t k, k ≠ p.row t → k ≠ p.row (finRotate n t) →
    (∀ s, p.group s = t → d.contains s → resident s k = true) ∨
    (resident (p.leader p.anchor) k = true ∧ ∀ s, p.group s ≠ t → d.contains s → resident s k = true)

theorem checked (d : Record) (h : p.valid d = true) : p.Checked d := by
  have all (s : Mask) (m : d.contains s) : s ∈ p.vertices := by
    have w := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    rw [← bit_word, w]
    exact m
  simp only [valid,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,
    Bool.not_eq_true',beq_iff_eq,bne_iff_ne,Bool.or_eq_true,true_implies] at h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro t u same
    exact (((h.2 t).1.1.1.1.1.1 u).resolve_left (not_not.mpr same))
  · exact fun t => (h.2 t).1.1.1.1.1.2
  · rintro _ s rfl hs
    exact (h.1.2 s (all s hs)).1
  · rintro _ s rfl hs
    exact (h.1.2 s (all s hs)).2
  · intro t
    have a := (h.2 t).1
    exact ⟨a.1.1.1.2,a.1.1.2,a.1.2,a.2⟩
  · intro t i a b
    have c := (h.2 t).2 i
    simp only [others,Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne,
      List.all_eq_true,a,b,false_or] at c
    rcases c with same | ⟨hit,other⟩
    · exact Or.inl fun s e m => (same s (all s m)).resolve_left (not_not.mpr e)
    · exact Or.inr ⟨hit,fun s e m => (other s (all s m)).resolve_left e⟩

end Plan

inductive Grouping where
  | triangle (p : Plan 3)
  | quadrangle (p : Plan 4)

def Grouping.valid (d : Record) : Grouping → Bool
  | .triangle p => p.valid d
  | .quadrangle p => p.valid d

def coveredBy (e : Entry) (plans : List Grouping) : Bool :=
  e.records.length == plans.length &&
    (e.records.zip plans).all (fun a => Grouping.valid a.1 a.2)

theorem grouped_of_covered {e : Entry} {plans : List Grouping} (ok : coveredBy e plans = true)
    {d : Record} (hd : d ∈ e.records) :
    ∃ p ∈ plans, Grouping.valid d p = true := by
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp hd
  have hp : i < plans.length := by rwa [← eq_of_beq len]
  refine ⟨plans[i],List.getElem_mem ..,?_⟩
  apply List.all_eq_true.mp all (e.records[i],plans[i])
  apply List.mem_iff_getElem.mpr
  exact ⟨i,by simp [List.length_zip,h,hp],by simp⟩

end Maths.SixSpeciesClassification.CondensedReturns
