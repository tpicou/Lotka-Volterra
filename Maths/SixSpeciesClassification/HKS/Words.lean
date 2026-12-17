import Maths.SixSpeciesClassification.HKS.Location

/-! The ten odd cycle words cover all the failed sign words that can
remain after testing cycle products. The signs are read in the direction
of the cycle, starting at vertex zero. -/
namespace Maths.SixSpeciesClassification.HKS

/-- Sign words, read along the cycle from species 0 (true = positive edge):
`---`, `+---`, `++---`, `+-+--`, `-----`, `+++---`, `++-+--`, `++--+-`,
`+-+-+-`, `+-----`. -/
inductive OddCycle | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10
  deriving DecidableEq

instance : Fintype OddCycle where
  elems := {.c1,.c2,.c3,.c4,.c5,.c6,.c7,.c8,.c9,.c10}
  complete := by intro t; cases t <;> decide

def OddCycle.word : OddCycle → List Bool
  | .c1 => [false,false,false]
  | .c2 => [true,false,false,false]
  | .c3 => [true,true,false,false,false]
  | .c4 => [true,false,true,false,false]
  | .c5 => [false,false,false,false,false]
  | .c6 => [true,true,true,false,false,false]
  | .c7 => [true,true,false,true,false,false]
  | .c8 => [true,true,false,false,true,false]
  | .c9 => [true,false,true,false,true,false]
  | .c10 => [true,false,false,false,false,false]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- The lookup compares lengths as well as letters, including the
last letter for the edge that goes back to the first vertex. -/
theorem rotate_word :
    ∀ (d : Fin 6) (w : Fin (d.val+1) → Bool), 2 ≤ d.val+1 →
    (∏ i, if w i then (1 : ℤ) else -1) < 0 → (¬ ∃! i, w i = false) →
    ∃ (k : Fin (d.val+1)) (t : OddCycle), t.word.length = d.val+1 ∧
      ∀ i : Fin (d.val+1), t.word[i.val]? = some (w (i+k)) := by
  unfold ExistsUnique
  decide +kernel

end Maths.SixSpeciesClassification.HKS
