import Maths.SixSpeciesClassification.Hybrid.ADOther
import Maths.SixSpeciesClassification.Hybrid.ADFormal

/-! Three sign tests on the record's full formal-face word. -/
namespace Maths.SixSpeciesClassification.Hybrid.AD.Other
open Joint60Support (Species)
open Joint60Support.Species
open ProfileAUVWMixtures (Mask)
open Raw (Point)
open CondensedReturns (Record)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def check (pt : Point) (d : Record) : Bool :=
  (low pt d (face pt "DEF") A && low pt d (face pt "DEF") B) ||
  ((high pt d (face pt "CEF") A && (high pt d (face pt "CEF") D &&
    (high pt d (face pt "ACEF") B && (low pt d (face pt "ACEF") D &&
      low pt d (face pt "CDEF") B)))) ||
  (high pt d (face pt "CEF") A && (low pt d (face pt "CDEF") A &&
    (high pt d (face pt "CDEF") B && (low pt d (face pt "ACEF") B &&
      ((high pt d (face pt "BCF") A && (low pt d (face pt "BCF") D &&
        high pt d (face pt "CF") B)) ||
      (high pt d (face pt "BCEF") A && (low pt d (face pt "BCEF") D &&
        high pt d (face pt "CEF") B))))))))

variable {pt : Point} {d : Record} {p : Parameters} {x : Mask → Species → ℝ}

theorem excludes (t : Law pt d p x) (q : Species → ℝ) (hq : ∀ i, 0 < q i)
    (eq : ∀ i, rate p q i = 0) (ok : check pt d = true) : False := by
  simp only [check, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at ok
  rcases ok with ⟨da,db⟩ | ⟨ca,cd,bu,du,bv⟩ | ⟨ca,av,bv,bu,z⟩
  · exact def_face hq eq
      (t.zero (face pt "DEF") A (by cases pt <;> decide +kernel))
      (t.zero (face pt "DEF") B (by cases pt <;> decide +kernel))
      (t.zero (face pt "DEF") C (by cases pt <;> decide +kernel))
      (t.eqn (face pt "DEF") E (by cases pt <;> decide +kernel))
      (t.eqn (face pt "DEF") F (by cases pt <;> decide +kernel))
      (t.loss _ A da) (t.loss _ B db)
  · exact pair
      (t.pos (face pt "ACEF") (face pt "CEF") A (by cases pt <;> decide +kernel) ca)
      (t.zero (face pt "ACEF") B (by cases pt <;> decide +kernel))
      (t.zero (face pt "ACEF") D (by cases pt <;> decide +kernel))
      (t.zero (face pt "CDEF") A (by cases pt <;> decide +kernel))
      (t.zero (face pt "CDEF") B (by cases pt <;> decide +kernel))
      (t.pos (face pt "CDEF") (face pt "CEF") D (by cases pt <;> decide +kernel) cd)
      (t.eqn (face pt "ACEF") C (by cases pt <;> decide +kernel))
      (t.eqn (face pt "ACEF") F (by cases pt <;> decide +kernel))
      (t.eqn (face pt "CDEF") C (by cases pt <;> decide +kernel))
      (t.eqn (face pt "CDEF") F (by cases pt <;> decide +kernel))
      (t.eqn (face pt "CDEF") D (by cases pt <;> decide +kernel))
      (t.gain _ B bu) (t.loss _ B bv) (t.loss _ D du)
  · have finish (s : Mask) (za : x s A = 0) (zb : 0 < x s B) (zd : x s D = 0)
        (zbr : rate p (x s) B = 0) (zf : rate p (x s) F = 0)
        (az : high pt d s A = true) (dz : low pt d s D = true) : False :=
      triple
        (t.pos (face pt "ACEF") (face pt "CEF") A (by cases pt <;> decide +kernel) ca)
        (t.zero (face pt "ACEF") B (by cases pt <;> decide +kernel))
        (t.zero (face pt "ACEF") D (by cases pt <;> decide +kernel))
        (t.zero (face pt "CDEF") A (by cases pt <;> decide +kernel))
        (t.zero (face pt "CDEF") B (by cases pt <;> decide +kernel))
        za zb zd
        (t.eqn (face pt "ACEF") A (by cases pt <;> decide +kernel))
        (t.eqn (face pt "ACEF") C (by cases pt <;> decide +kernel))
        (t.eqn (face pt "ACEF") E (by cases pt <;> decide +kernel))
        (t.eqn (face pt "ACEF") F (by cases pt <;> decide +kernel))
        (t.eqn (face pt "CDEF") C (by cases pt <;> decide +kernel))
        (t.eqn (face pt "CDEF") D (by cases pt <;> decide +kernel))
        (t.eqn (face pt "CDEF") E (by cases pt <;> decide +kernel))
        zbr zf (t.loss _ B bu) (t.loss _ A av) (t.gain _ B bv) (t.gain s A az) (t.loss s D dz)
    rcases z with ⟨az,dz,bz⟩ | ⟨az,dz,bz⟩
    · exact finish (face pt "BCF")
        (t.zero _ A (by cases pt <;> decide +kernel))
        (t.pos _ (face pt "CF") B (by cases pt <;> decide +kernel) bz)
        (t.zero _ D (by cases pt <;> decide +kernel))
        (t.eqn _ B (by cases pt <;> decide +kernel))
        (t.eqn _ F (by cases pt <;> decide +kernel)) az dz
    · exact finish (face pt "BCEF")
        (t.zero _ A (by cases pt <;> decide +kernel))
        (t.pos _ (face pt "CEF") B (by cases pt <;> decide +kernel) bz)
        (t.zero _ D (by cases pt <;> decide +kernel))
        (t.eqn _ B (by cases pt <;> decide +kernel))
        (t.eqn _ F (by cases pt <;> decide +kernel)) az dz

open Lean Elab Command in
run_cmd do
  for decl in #[``excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.AD.Other
