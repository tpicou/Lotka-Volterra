import Maths.SixSpeciesClassification.CondensedCatalogue
import Maths.SixSpeciesClassification.CondensedReturnRules

namespace Maths.SixSpeciesClassification.CondensedReturns

structure Entry where
  key : Nat × Nat
  records : List Record

/-- Bit 64*i+s means species i is resident on support s. -/
def residentBits : Nat :=
  0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa

theorem residentBits_spec : ∀ (s : Fin 64) (i : Fin 6),
    residentBits.testBit (64*i.val+s.val) = ProfileAUVWMixtures.resident s i := by
  decide +kernel

def Entry.valid (e : Entry) : Bool :=
  !e.records.isEmpty && decide (e.records.length < 128) && e.records.all fun r =>
    decide (0 < r.scope ∧ r.scope < 2^63 ∧ r.scope % 2 = 0 ∧
      r.high < 2^384 ∧ r.low < 2^384 ∧ r.high &&& r.low = 0 ∧ r.high &&& residentBits = 0)

inductive Verified : List Entry → Prop where
  | nil : Verified []
  | cons {a b : Nat} {rs : List Record} {xs : List Entry} (proof : Refuted a b rs)
      (tail : Verified xs) : Verified (⟨(a,b),rs⟩ :: xs)

theorem Verified.lookup {xs : List Entry} (checked : Verified xs) (e : Entry) (mem : e ∈ xs) :
    Refuted e.key.1 e.key.2 e.records := by
  induction checked with
  | nil => simp at mem
  | cons proof _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact proof
    · exact ih later

end Maths.SixSpeciesClassification.CondensedReturns
