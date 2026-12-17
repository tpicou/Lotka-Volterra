import Maths.SixSpeciesClassification.Hybrid.ADFormal
import Maths.SixSpeciesClassification.Hybrid.ADX

/-! One formal comparison on six triples of faces. The B component at the
first two faces is either zero on both or the intrinsic B rate on both.
Only the intermediate case, with B present at the third face alone, needs
a further positive sign from the face obtained by deleting B. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.X
open Joint60Support (Species)
open Joint60Support.Species
open ProfileAUVWMixtures (Mask resident)
open Raw (Point index)
open CondensedReturns (Record)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

inductive Mode | cf | cef | bcf | bcef | bcfB | bcefB
open Mode

def common : Mode → Bool
  | bcfB | bcefB => true
  | _ => false

def hasB : Mode → Bool
  | cf | cef => false
  | _ => true

def u (pt : Point) (m : Mode) := face pt (if common m then "ABCE" else "ACE")
def v (pt : Point) (m : Mode) := face pt (if common m then "BCDE" else "CDE")
def z (pt : Point) (m : Mode) := face pt (match m with
  | cf => "CF"
  | cef => "CEF"
  | bcf | bcfB => "BCF"
  | bcef | bcefB => "BCEF")

def withoutA (pt : Point) (m : Mode) := face pt (if common m then "BCE" else "CE")
def withoutF (pt : Point) (m : Mode) := face pt (match m with
  | cf => "C"
  | cef => "CE"
  | bcf | bcfB => "BC"
  | bcef | bcefB => "BCE")
def withoutB (pt : Point) (m : Mode) := face pt (match m with
  | cf | bcf | bcfB => "CF"
  | cef | bcef | bcefB => "CEF")

def checkOne (pt : Point) (d : Record) (m : Mode) : Bool :=
  low pt d (z pt m) D && (high pt d (z pt m) A &&
  (low pt d (v pt m) A && (low pt d (u pt m) F &&
  (high pt d (withoutA pt m) A && (high pt d (withoutF pt m) F &&
  (if hasB m && !common m then high pt d (withoutB pt m) B else true))))))

def check (pt : Point) (d : Record) : Bool :=
  [cf, cef, bcf, bcef, bcfB, bcefB].any (checkOne pt d)

theorem marks (pt : Point) (m : Mode) :
    erased pt (u pt m) (withoutA pt m) A = true ∧
    erased pt (z pt m) (withoutF pt m) F = true ∧
    (hasB m = true → erased pt (z pt m) (withoutB pt m) B = true) ∧
    (common m = true → hasB m = true) ∧
    resident (u pt m) (index pt B) = common m ∧
    resident (v pt m) (index pt B) = common m ∧
    resident (z pt m) (index pt B) = hasB m ∧
    resident (u pt m) (index pt A) = true ∧
    resident (u pt m) (index pt C) = true ∧
    resident (u pt m) (index pt D) = false ∧
    resident (u pt m) (index pt E) = true ∧
    resident (u pt m) (index pt F) = false ∧
    resident (v pt m) (index pt A) = false ∧
    resident (v pt m) (index pt C) = true ∧
    resident (v pt m) (index pt D) = true ∧
    resident (v pt m) (index pt E) = true ∧
    resident (v pt m) (index pt F) = false ∧
    resident (z pt m) (index pt A) = false ∧
    resident (z pt m) (index pt D) = false ∧
    resident (z pt m) (index pt F) = true := by
  cases pt <;> cases m <;> decide +kernel

variable {pt : Point} {d : Record} {p : Parameters} {x : Mask → Species → ℝ}

theorem rejectOne (t : Law pt d p x) (m : Mode) (ok : checkOne pt d m = true) : False := by
  simp only [checkOne, Bool.and_eq_true_iff] at ok
  obtain ⟨dz,az,av,fu,ha,hf,hb⟩ := ok
  obtain ⟨ea,ef,eb,present,ub,vb,zb,ua,uc,ud,ue,uf,va,vc,vd,ve,vf,za,zd,zf⟩ := marks pt m
  have Au := t.pos _ _ _ ea ha
  have Fz := t.pos _ _ _ ef hf
  have U0 := t.zero _ _ uf
  have V0 := t.zero _ _ vf
  have same : x (v pt m) B = x (u pt m) B ∧ x (u pt m) B ≤ x (z pt m) B := by
    cases c : common m with
    | false =>
      rw [t.zero _ _ (vb.trans c), t.zero _ _ (ub.trans c)]
      refine ⟨rfl, ?_⟩
      cases h : hasB m with
      | false => exact (t.zero _ _ (zb.trans h)).ge
      | true =>
        have up : high pt d (withoutB pt m) B = true := by simpa [h,c] using hb
        exact (t.pos _ _ _ (eb h) up).le
    | true =>
      have a := t.eqn _ _ (ub.trans c)
      have b := t.eqn _ _ (vb.trans c)
      have y := t.eqn _ _ (zb.trans (present c))
      rw [rate, U0] at a
      rw [rate, V0] at b
      rw [rate] at y
      constructor
      · linarith only [a,b]
      · linarith only [a,y,mul_pos p.hd Fz]
  have U1 := t.zero _ _ ud
  have V1 := t.zero _ _ va
  have Z0 := t.zero _ _ za
  have Z1 := t.zero _ _ zd
  refine excludes p (x (u pt m) B) (x (u pt m) A) (x (u pt m) C) (x (u pt m) E)
    (x (v pt m) C) (x (v pt m) D) (x (v pt m) E)
    (x (z pt m) B) (x (z pt m) C) (x (z pt m) E) (x (z pt m) F)
    (t.eqn _ _ ua) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ same.2 Fz Au
  · simpa [rate, U0] using t.eqn _ _ uc
  · simpa [rate, U1] using t.eqn _ _ ue
  · simpa [rate, V0, same.1] using t.eqn _ _ vc
  · simpa [rate, V1] using t.eqn _ _ vd
  · simpa [rate, V1, same.1] using t.eqn _ _ ve
  · simpa [rate, Z1] using t.eqn _ _ zf
  · simpa [rate, V1] using t.loss _ _ av
  · simpa [rate, Z0, Z1] using t.loss _ _ dz
  · simpa [rate, U0, U1] using t.loss _ _ fu
  · simpa [rate, Z0] using t.gain _ _ az

theorem reject (t : Law pt d p x) (ok : check pt d = true) : False := by
  obtain ⟨m, _, h⟩ := List.any_eq_true.mp ok
  exact rejectOne t m h

open Lean Elab Command in
run_cmd do
  for decl in #[``marks, ``rejectOne, ``reject] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.X
