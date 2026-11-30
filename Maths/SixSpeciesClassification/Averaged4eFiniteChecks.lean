import Maths.SixSpeciesClassification.Averaged4eCoefficients
import Maths.SixSpeciesClassification.Averaged4ePlacement
import Maths.SixSpeciesClassification.Averaged4eFacetCertificate
import Maths.SixSpeciesClassification.Averaged4eSubfacesCertificate
import Maths.SixSpeciesClassification.Averaged4ePlacementCertificate

/-! Bind every input of the three LRAT refutations to the complementary
coordinates, invasion signs and occupied-support graph of the actual system. -/
namespace Maths.SixSpeciesClassification.Averaged4eFiniteChecks
open Maths.Counterexample Averaged4eRealization Averaged4eCoefficients
open Averaged4eClauses Averaged4eGeometry Averaged4eInterpretation
open ProfileAUVWMixtures ProfileAUVWClauses ProfileAUVWSignEquation
noncomputable section

theorem realized_rows {B : Interaction} (hB : Realizes B) (q : State)
    (hq : ∀ i, 0 < q i) (s t : Mask) (i : Fin 6) (absent : resident t i = false) :
    Realized (fun a : Slot => coordAt (params B q) a.1 a.2) (entries s t i) := by
  let p := params B q
  obtain ⟨hp,rep⟩ := normalized_representation hB q hq
  have diag (j : Fin 6) : BulkAveraged4e.matrix p j j = -1 := by
    rw [show BulkAveraged4e.matrix p = _ from rep]
    exact PositiveEquilibriumNormalization.diagonal_minus_one B q (diagonal_negative hB) hq j
  have signs (i j : Fin 6) : ProfileACanonical.RealizesSign (pattern i j) (BulkAveraged4e.matrix p i j) := by
    rw [show BulkAveraged4e.matrix p = _ from rep]
    have same := PositiveEquilibriumNormalization.interaction_signs B q (diagonal_negative hB) hq i j
    exact ⟨fun h => same.2.2.mpr ((hB i j).1 h), fun h => same.2.1.mpr ((hB i j).2.1 h),
      fun h => same.1.mpr ((hB i j).2.2 h)⟩
  have coeff (j : Fin 6) : Averaged4eSignData.coeffSign t i (col s j) =
      ProfileAUVWPolynomial.classify (coefficient t i (ProfileAUVWSignedBasis.column s j)) := by
    rw [coeff_checked t i absent,fast_eq]
    rfl
  change Realized (fun a : Slot => ProfileAUVWBasis.coord (-BulkAveraged4e.matrix p)
    (BulkAveraged4e.intrinsic p) (resident a.1) a.2) (entries s t i)
  simpa only [entries,coeff] using slots_realized _ (Averaged4ePrincipal.displayed_principal p hp)
    diag signs (BulkAveraged4e.intrinsic p) s t i

theorem impossible {B : Interaction} (hB : Realizes B) (q : State) (hq : ∀ i, 0 < q i)
    (test : Query) : Averaged4ePlacement.Impossible B q test := by
  intro w scenario
  have valid := laws test _ (normalized_representation hB q hq).1 (realized_rows hB q hq) w scenario
  cases test with
  | facet => exact Averaged4eFinite.facet _ valid
  | subfaces => exact Averaged4eFinite.subfaces _ valid
  | root => exact Averaged4eFinite.root _ valid

end
end Maths.SixSpeciesClassification.Averaged4eFiniteChecks
