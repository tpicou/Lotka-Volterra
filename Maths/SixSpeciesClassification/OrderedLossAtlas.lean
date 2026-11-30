import Maths.SixSpeciesClassification.OrderedLossFamily
import Maths.SixSpeciesClassification.FamilyOrderCertificate

namespace Maths.SixSpeciesClassification.OrderedLossAtlas
open OrderedLossFamily FamilyOrderCertificate

def row0 : Row := ⟨[24,26,49,50,52],[(50,3,false),(52,3,true)]⟩
def row1 : Row := ⟨[24,49,50,52],[(50,3,false),(24,5,false)]⟩
def row2 : Row := ⟨[24,34,49,52],[(34,4,false)]⟩
def row3 : Row := ⟨[24,26,34,49,52],[(34,4,false),(24,5,false)]⟩
def row4 : Row := ⟨[24,26,34,35,49,52],[(34,4,false),(24,5,false)]⟩
def row5 : Row := ⟨[24,34,35,49,52],[(49,1,false),(52,1,true),(34,4,false),(24,5,false)]⟩
def row6 : Row := ⟨[34,35,49,52,56],[(49,1,false),(34,4,false)]⟩
def row7 : Row := ⟨[49,50,52,56],[(50,3,false),(52,3,true)]⟩
def row8 : Row := ⟨[34,49,52,56],[(34,4,false)]⟩

def rows : List Row := [row0,row1,row2,row3,row4,row5,row6,row7,row8]

def config : Config where
  pattern o := OrderedLossFamily.pattern (Fin.ofNat 4 o.val)
  rowBits i := if i = 0 then [0,1] else []
  row_binding := by
    intro o b i same j
    by_cases hi : i = 0
    · subst i
      have mask : Fin.ofNat 4 o.val = Fin.ofNat 4 b.val := by
        apply (by decide : ∀ u v : Fin 4, u.val.testBit 0 = v.val.testBit 0 →
          u.val.testBit 1 = v.val.testBit 1 → u = v)
        · simpa only [(by decide : ∀ u : Fin 64, (Fin.ofNat 4 u.val).val.testBit 0 = switches u 0)] using same 0 (by decide)
        · simpa only [(by decide : ∀ u : Fin 64, (Fin.ofNat 4 u.val).val.testBit 1 = switches u 1)] using same 1 (by decide)
      rw [mask]
    · simp [OrderedLossFamily.pattern,hi]
  atlas := rows
  proper_rows := by decide

end Maths.SixSpeciesClassification.OrderedLossAtlas
