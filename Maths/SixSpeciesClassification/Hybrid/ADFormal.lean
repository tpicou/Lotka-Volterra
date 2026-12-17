import Maths.SixSpeciesClassification.Hybrid.ADRaw
import Maths.SixSpeciesClassification.Hybrid.ADPrincipal

/-! A record constrains growth even at unvisited formal faces. Positivity
of a resident is tested by deleting it and reading the invasion sign at
that smaller face. Nothing here presumes positivity on a formal face. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD
open Maths.Counterexample CondensedReturns ProfileAFormalFaces
open Joint60Support (Species)
open ProfileAUVWMixtures (Mask resident)
open Raw (Point key index)
open CondensedFacetTransport (Realizes)
open Joint60Faces (population)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def face (pt : Point) (s : String) : Mask :=
  match pt, s with
  | .p1442, "A" => 1
  | .p1442, "B" => 2
  | .p1442, "AB" => 3
  | .p1442, "C" => 4
  | .p1442, "AC" => 5
  | .p1442, "BC" => 6
  | .p1442, "ABC" => 7
  | .p1442, "D" => 8
  | .p1442, "AD" => 9
  | .p1442, "BD" => 10
  | .p1442, "ABD" => 11
  | .p1442, "CD" => 12
  | .p1442, "ACD" => 13
  | .p1442, "BCD" => 14
  | .p1442, "ABCD" => 15
  | .p1442, "E" => 32
  | .p1442, "AE" => 33
  | .p1442, "BE" => 34
  | .p1442, "ABE" => 35
  | .p1442, "CE" => 36
  | .p1442, "ACE" => 37
  | .p1442, "BCE" => 38
  | .p1442, "ABCE" => 39
  | .p1442, "DE" => 40
  | .p1442, "ADE" => 41
  | .p1442, "BDE" => 42
  | .p1442, "ABDE" => 43
  | .p1442, "CDE" => 44
  | .p1442, "ACDE" => 45
  | .p1442, "BCDE" => 46
  | .p1442, "ABCDE" => 47
  | .p1442, "F" => 16
  | .p1442, "AF" => 17
  | .p1442, "BF" => 18
  | .p1442, "ABF" => 19
  | .p1442, "CF" => 20
  | .p1442, "ACF" => 21
  | .p1442, "BCF" => 22
  | .p1442, "ABCF" => 23
  | .p1442, "DF" => 24
  | .p1442, "ADF" => 25
  | .p1442, "BDF" => 26
  | .p1442, "ABDF" => 27
  | .p1442, "CDF" => 28
  | .p1442, "ACDF" => 29
  | .p1442, "BCDF" => 30
  | .p1442, "ABCDF" => 31
  | .p1442, "EF" => 48
  | .p1442, "AEF" => 49
  | .p1442, "BEF" => 50
  | .p1442, "ABEF" => 51
  | .p1442, "CEF" => 52
  | .p1442, "ACEF" => 53
  | .p1442, "BCEF" => 54
  | .p1442, "ABCEF" => 55
  | .p1442, "DEF" => 56
  | .p1442, "ADEF" => 57
  | .p1442, "BDEF" => 58
  | .p1442, "ABDEF" => 59
  | .p1442, "CDEF" => 60
  | .p1442, "ACDEF" => 61
  | .p1442, "BCDEF" => 62
  | .p1442, "ABCDEF" => 63
  | .p1743, "A" => 1
  | .p1743, "B" => 16
  | .p1743, "AB" => 17
  | .p1743, "C" => 2
  | .p1743, "AC" => 3
  | .p1743, "BC" => 18
  | .p1743, "ABC" => 19
  | .p1743, "D" => 4
  | .p1743, "AD" => 5
  | .p1743, "BD" => 20
  | .p1743, "ABD" => 21
  | .p1743, "CD" => 6
  | .p1743, "ACD" => 7
  | .p1743, "BCD" => 22
  | .p1743, "ABCD" => 23
  | .p1743, "E" => 32
  | .p1743, "AE" => 33
  | .p1743, "BE" => 48
  | .p1743, "ABE" => 49
  | .p1743, "CE" => 34
  | .p1743, "ACE" => 35
  | .p1743, "BCE" => 50
  | .p1743, "ABCE" => 51
  | .p1743, "DE" => 36
  | .p1743, "ADE" => 37
  | .p1743, "BDE" => 52
  | .p1743, "ABDE" => 53
  | .p1743, "CDE" => 38
  | .p1743, "ACDE" => 39
  | .p1743, "BCDE" => 54
  | .p1743, "ABCDE" => 55
  | .p1743, "F" => 8
  | .p1743, "AF" => 9
  | .p1743, "BF" => 24
  | .p1743, "ABF" => 25
  | .p1743, "CF" => 10
  | .p1743, "ACF" => 11
  | .p1743, "BCF" => 26
  | .p1743, "ABCF" => 27
  | .p1743, "DF" => 12
  | .p1743, "ADF" => 13
  | .p1743, "BDF" => 28
  | .p1743, "ABDF" => 29
  | .p1743, "CDF" => 14
  | .p1743, "ACDF" => 15
  | .p1743, "BCDF" => 30
  | .p1743, "ABCDF" => 31
  | .p1743, "EF" => 40
  | .p1743, "AEF" => 41
  | .p1743, "BEF" => 56
  | .p1743, "ABEF" => 57
  | .p1743, "CEF" => 42
  | .p1743, "ACEF" => 43
  | .p1743, "BCEF" => 58
  | .p1743, "ABCEF" => 59
  | .p1743, "DEF" => 44
  | .p1743, "ADEF" => 45
  | .p1743, "BDEF" => 60
  | .p1743, "ABDEF" => 61
  | .p1743, "CDEF" => 46
  | .p1743, "ACDEF" => 47
  | .p1743, "BCDEF" => 62
  | .p1743, "ABCDEF" => 63
  | _, _ => 0

def high (pt : Point) (d : Record) (s : Mask) (i : Species) : Bool :=
  !resident s (index pt i) && d.high.testBit (64*(index pt i).val+s.val)

def low (pt : Point) (d : Record) (s : Mask) (i : Species) : Bool :=
  !resident s (index pt i) && d.low.testBit (64*(index pt i).val+s.val)

def erased (pt : Point) (s t : Mask) (i : Species) : Bool :=
  resident s (index pt i) &&
    decide (∀ j, resident t j = (resident s j && decide (j ≠ index pt i)))

structure Law (pt : Point) (d : Record) (p : Parameters) (x : Mask → Species → ℝ) : Prop where
  zero (s : Mask) (i : Species) (h : resident s (index pt i) = false) : x s i = 0
  eqn (s : Mask) (i : Species) (h : resident s (index pt i) = true) : rate p (x s) i = 0
  gain (s : Mask) (i : Species) (h : high pt d s i = true) : 0 < rate p (x s) i
  loss (s : Mask) (i : Species) (h : low pt d s i = true) : rate p (x s) i ≤ 0
  pos (s t : Mask) (i : Species) (er : erased pt s t i = true)
    (h : high pt d t i = true) : 0 < x s i

namespace Formal
variable {pt : Point} {σ : Equiv.Perm (Fin 6)} {Q : Interaction} {r : State} {d : Record}

theorem law (h : Realizes (key pt).1 (key pt).2 (relabel σ Q))
    (principal : PrincipalGrowth.PrincipalPositive 6 (-Q)) (agree : d.agrees (positive σ Q r)) :
    Law pt d (Raw.params h (r ∘ σ)) (fun s i => population σ Q r s (index pt i)) := by
  have up (s : Mask) (i : Species) (ok : high pt d s i = true) :
      positive σ Q r s (index pt i) := by
    obtain ⟨m,b⟩ := Bool.and_eq_true_iff.mp ok
    exact (agree s _ (by simpa using m : resident s (index pt i) = false)).1 b
  have sign (s : Mask) (i : Species) :
      positive σ Q r s (index pt i) ↔
      0 < rate (Raw.params h (r ∘ σ)) (fun j => population σ Q r s (index pt j)) i := by
    unfold positive
    rw [← Joint60Faces.growth, Raw.growth h]
    exact mul_pos_iff_of_pos_left (Raw.speed_pos h i)
  constructor
  · intro s i miss
    exact formalFace_absent Q r _ (σ (index pt i))
      (mt (mem_display σ s (index pt i)).mp (Bool.eq_false_iff.mp miss))
  · intro s i inside
    have g := formalRate_resident_of_principal Q r principal _ _
      ((mem_display σ s (index pt i)).mpr inside)
    rw [← Joint60Faces.growth, Raw.growth h] at g
    exact (mul_eq_zero.mp g).resolve_left (Raw.speed_pos h i).ne'
  · exact fun s i ok => (sign s i).mp (up s i ok)
  · intro s i ok
    obtain ⟨m,b⟩ := Bool.and_eq_true_iff.mp ok
    exact le_of_not_gt (mt (sign s i).mpr ((agree s _ (by simpa using m : resident s (index pt i) = false)).2 b))
  · intro s t i er ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp er
    exact (Principal.population_pos_iff Q r principal σ s t _ a (of_decide_eq_true b)).mpr (up t i ok)

theorem equilibrium {q : State} (h : Realizes (key pt).1 (key pt).2 Q)
    (eq : ∀ i, perCapita Q r q i = 0) (i : Species) :
    rate (Raw.params h r) (fun j => q (index pt j)) i = 0 := by
  have e := eq (index pt i)
  rw [Raw.growth h] at e
  exact (mul_eq_zero.mp e).resolve_left (Raw.speed_pos h i).ne'


open Lean Elab Command in
run_cmd do
  for decl in #[``law, ``equilibrium] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.Formal
