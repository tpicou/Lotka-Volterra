import Maths.SixSpeciesClassification.DistinctRealization

namespace Maths.SixSpeciesClassification.DistinctCensus
open Maths.Counterexample DistinctRealization

/-- Census keys in m, n, t, p bit order. -/
def keys : Fin 16 → Nat × Nat :=
  ![(0x346c18460, 0x240018400),
    (0x1cd50aa20, 0xc800a000),
    (0x1cdc28850, 0x9028800),
    (0x347962c10, 0x3822000),
    (0x569198260, 0x440018200),
    (0x4e51ca520, 0x440100500),
    (0x1cdc68850, 0x9028800),
    (0x1cbc63a10, 0x9020a00),
    (0x1e94a8320, 0x148000300),
    (0x74790a610, 0x20300a000),
    (0x1cbc70520, 0x140400500),
    (0x74794a610, 0x20300a000),
    (0x4e594a520, 0x440100500),
    (0x5cb562310, 0x109000300),
    (0x1cbc71a10, 0x9020a00),
    (0x6c78d9310, 0x205000300)]

def permutation : Fin 16 → Equiv.Perm (Fin 6) :=
  ![⟨![0,1,2,3,4,5], ![0,1,2,3,4,5], by decide, by decide⟩,
    ⟨![0,4,2,1,3,5], ![0,3,2,4,1,5], by decide, by decide⟩,
    ⟨![0,1,2,3,5,4], ![0,1,2,3,5,4], by decide, by decide⟩,
    ⟨![0,3,2,1,5,4], ![0,3,2,1,5,4], by decide, by decide⟩,
    ⟨![0,1,2,4,3,5], ![0,1,2,4,3,5], by decide, by decide⟩,
    ⟨![0,3,1,4,2,5], ![0,2,4,1,3,5], by decide, by decide⟩,
    ⟨![0,1,2,3,5,4], ![0,1,2,3,5,4], by decide, by decide⟩,
    ⟨![0,2,1,3,5,4], ![0,2,1,3,5,4], by decide, by decide⟩,
    ⟨![0,4,1,2,3,5], ![0,2,3,4,1,5], by decide, by decide⟩,
    ⟨![0,5,2,1,3,4], ![0,3,2,4,5,1], by decide, by decide⟩,
    ⟨![0,3,1,2,4,5], ![0,2,3,1,4,5], by decide, by decide⟩,
    ⟨![0,5,2,1,3,4], ![0,3,2,4,5,1], by decide, by decide⟩,
    ⟨![0,3,1,4,2,5], ![0,2,4,1,3,5], by decide, by decide⟩,
    ⟨![0,5,1,3,2,4], ![0,2,4,3,5,1], by decide, by decide⟩,
    ⟨![0,2,1,3,5,4], ![0,2,1,3,5,4], by decide, by decide⟩,
    ⟨![0,5,1,2,3,4], ![0,2,3,4,5,1], by decide, by decide⟩]

def canonicalPattern (o : Fin 16) (i j : Fin 6) : ProfileACanonical.ArcSign :=
  if i = j ∨ (keys o).2.testBit (6*j.val+i.val) then 2
  else if (keys o).1.testBit (6*j.val+i.val) then 1 else 0

theorem distinct_keys : ∀ a b, keys a = keys b ↔ a = b := by decide

theorem key_binding : ∀ o i j, variant o i j =
    canonicalPattern o (permutation o i) (permutation o j) := by decide

end Maths.SixSpeciesClassification.DistinctCensus
