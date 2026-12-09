import Maths.LotkaVolterraRelayReduction.CertifiedBasin
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Maths.LotkaVolterraRelayReduction.Catalogue

def schurA {n m : ℕ} (A : Fin n → Fin n → ℚ) (k : Fin n) (keep : Fin m → Fin n)
    (i j : Fin m) : ℚ := A (keep i) (keep j) - A (keep i) k * A k (keep j) / A k k

def schurR {n m : ℕ} (A : Fin n → Fin n → ℚ) (r : Fin n → ℚ)
    (k : Fin n) (keep : Fin m → Fin n) (i : Fin m) : ℚ :=
  r (keep i) - A (keep i) k * r k / A k k

def supportMask {n : ℕ} (s : Finset (Fin n)) : Nat := ∑ i ∈ s, 2^i.val
def tableRow {n : ℕ} (rows : Array (Fin n → ℚ)) (s : Finset (Fin n)) : Fin n → ℚ :=
  rows[supportMask s]?.getD (fun _ => 0)

open CertifiedCycle
variable {n m u v k : ℕ} [NeZero k]
variable (S : Packet n u k) (R : Packet m v k) (pivot : Fin n) (keep : Fin m → Fin n)

/-- All coefficients, labels, node projections, and retained invasion rates in the deletion. -/
def SchurMatch : Prop :=
  S.A pivot pivot < 0 ∧ (∀ i j, keep i = keep j → i = j) ∧
  (∀ i, keep i ≠ pivot) ∧ (∀ j, j ≠ pivot → ∃ i, keep i = j) ∧
  (∀ i j, R.A i j = schurA S.A pivot keep i j) ∧ (∀ i, R.r i = schurR S.A S.r pivot keep i) ∧
  (∀ a, 0 < S.node a pivot) ∧ (∀ a i, R.node a i = S.node a (keep i)) ∧
  (∀ a i, R.r i + ∑ j, R.A i j * R.node a j =
    S.r (keep i) + ∑ j, S.A (keep i) j * S.node a j) ∧ (∀ i, R.q i = S.q (keep i)) ∧
  (∀ a i, (∃ j, (R.face a).order j = i) ↔ ∃ j, (S.face a).order j = keep i)
instance : Decidable (SchurMatch S R pivot keep) := by unfold SchurMatch; infer_instance

/-- Finite-data transfer of complete heteroclinic connections at original speed.
Each system solves its own ambient LV equation. The comparison identifies their
endpoints, supports through the endpoints, invasion rates and weights. -/
theorem preserves_connections (matchData : SchurMatch S R pivot keep)
    (sourceFits : S.Fits) (sourceValid : ∀ a, (S.face a).Valid)
    (reducedFits : R.Fits) (reducedValid : ∀ a, (R.face a).Valid) :
    SchurMatch S R pivot keep ∧ Realizes S.A S.r S.node S.q ∧ Realizes R.A R.r R.node R.q :=
  ⟨matchData,S.realizes sourceFits sourceValid,R.realizes reducedFits reducedValid⟩

/-- A checked resident Schur deletion with a certified facet cycle on both
sides preserves the ordered attracting cycle and its positive open basin property. -/
theorem preserves_attracting_cycle [NeZero n] [NeZero m]
    (GS : Geometry n k) (GR : Geometry m k) (matchData : SchurMatch S R pivot keep)
    (sourceFits : S.Fits) (sourceValid : ∀ a, (S.face a).Valid)
    (sourceGeo : GS.Valid S) (sourceStrict : ∀ i, (GS.ambient S).capRate i < 0) (ss : Geometry.Separated S)
    (reducedFits : R.Fits) (reducedValid : ∀ a, (R.face a).Valid)
    (reducedGeo : GR.Valid R) (reducedStrict : ∀ i, (GR.ambient R).capRate i < 0) (rs : Geometry.Separated R) :
    SchurMatch S R pivot keep ∧ GS.Conclusion S ∧ GR.Conclusion R :=
  ⟨matchData,Geometry.conclude sourceFits sourceValid sourceGeo sourceStrict ss,
    Geometry.conclude reducedFits reducedValid reducedGeo reducedStrict rs⟩

end Maths.LotkaVolterraRelayReduction.Catalogue
