import Maths.SixSpeciesClassification.ProfileAPermanence
import Maths.SixSpeciesClassification.ProfileAUVWPlacement
import Maths.SixSpeciesClassification.ProfileAUVWProof.UwFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.UwSubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.UwRoot
import Maths.SixSpeciesClassification.ProfileAUVWProof.VwFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.VwSubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.VwRoot
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvwFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvwSubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvwRoot
import Maths.SixSpeciesClassification.ProfileAUVWProof.WFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.WSubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.WRoot
import Maths.SixSpeciesClassification.ProfileAUVWProof.UFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.USubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.URoot
import Maths.SixSpeciesClassification.ProfileAUVWProof.VFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.VSubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.VRoot
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvFacet
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvSubfaces
import Maths.SixSpeciesClassification.ProfileAUVWProof.UvRoot

namespace Maths.SixSpeciesClassification.ProfileAUVWPermanence
open Maths.Counterexample ProfileAUVWCoverage ProfileAUVWRealization ProfileAUVWTransport
open ProfileAUVWInterpretation ProfileAUVWFinite ProfileAUVWClauses ProfileAUVWPlacement
noncomputable section

private theorem refutation (k : Relative) (test : Query) (v : Atom → Prop) : ¬Laws k test v := by
  cases k <;> cases test
  · exact uw_facet v
  · exact uw_subfaces v
  · exact uw_root v
  · exact vw_facet v
  · exact vw_subfaces v
  · exact vw_root v
  · exact uvw_facet v
  · exact uvw_subfaces v
  · exact uvw_root v
  · exact w_facet v
  · exact w_subfaces v
  · exact w_root v
  · exact u_facet v
  · exact u_subfaces v
  · exact u_root v
  · exact v_facet v
  · exact v_subfaces v
  · exact v_root v
  · exact uv_facet v
  · exact uv_subfaces v
  · exact uv_root v

/-- Every relevant boundary probability for the original flow satisfies the
vertex and growth conditions of at least one of its recorded roots. -/
theorem boundary_coverage {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) :
    BoundaryCoverage hB r q hq heq := by
  let p := params k B q
  obtain ⟨hp,rep⟩ := normalized_representation hB q hq
  have diag : ∀ i, ProfileAUVWExclusion.matrix p i i = -1 := by
    intro i
    rw [show ProfileAUVWExclusion.matrix p = normalizedDisplay k B q from rep]
    exact PositiveEquilibriumNormalization.diagonal_minus_one B q (diagonal_negative hB) hq _
  have signs (i j : Fin 6) : ProfileACanonical.RealizesSign (display k i j)
      (ProfileAUVWExclusion.matrix p i j) := by
    rw [show ProfileAUVWExclusion.matrix p = normalizedDisplay k B q from rep]
    exact normalized_signs hB q hq i j
  have excluded (test : Query) : Impossible k B q test := by
    intro w scenario
    apply refutation k test (interp p w)
    exact laws k test p hp (fun s row ok => realized_row k _
      (ProfileAUVWPrincipal.displayed_principal p hp) diag signs _ s row ok) w scenario
  exact boundary_coverage_of_finite_checks hB r q hq heq (escapes hB r q hq heq (excluded .subfaces))
    (sinks hB r q hq heq (excluded .facet)) (placement hB r q hq heq (excluded .root))

theorem permanent {k : Relative} {B : Interaction} (hB : Realizes k B)
    (r q : State) (hq : ∀ i, 0 < q i) (heq : ∀ i, perCapita B r q i = 0) :
    Permanent B r :=
  permanent_of_boundary_coverage hB r q hq heq (boundary_coverage hB r q hq heq)

/-- Qualitative permanence of each nonempty optional-arc specialization. -/
theorem qualitatively_permanent {k : Relative} {A : Interaction} (hA : Realizes k A) :
    QualitativelyPermanent A := by
  intro B signs r equilibrium
  obtain ⟨q,hq,heq⟩ := equilibrium
  apply permanent (k := k) (B := B) _ r q hq heq
  intro i j
  refine ⟨?_,fun h => (signs i j).2.mpr ((hA i j).2.1 h),
    fun h => (signs i j).1.mpr ((hA i j).2.2 h)⟩
  intro h
  have zero := (hA i j).1 h
  have transfer := signs i j
  rw [zero] at transfer
  exact le_antisymm (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.2.mp hb)))
    (le_of_not_gt (fun hb => (lt_irrefl _) (transfer.1.mp hb)))

end
end Maths.SixSpeciesClassification.ProfileAUVWPermanence

namespace Maths.SixSpeciesClassification.ProfileAFamily
open Maths.Counterexample ProfileACanonical ProfileAUVWRealization

/-- Presence of the displayed arcs at (0,2), (1,5), and (5,4), respectively. -/
def relative : Bool → Bool → Bool → Option Relative
  | false, false, false => none
  | true, false, false => some .u
  | false, true, false => some .v
  | false, false, true => some .w
  | true, true, false => some .uv
  | true, false, true => some .uw
  | false, true, true => some .vw
  | true, true, true => some .uvw

/-- The classifier's canonical sign matrix for the selected arcs. -/
def canonical (u v w : Bool) : Fin 6 → Fin 6 → ArcSign :=
  match relative u v w with
  | none => canonicalPattern
  | some k => pattern k

def relabel (u v w : Bool) : Equiv.Perm (Fin 6) :=
  match relative u v w with
  | none => sigma
  | some k => permutation k

/-- Every entry of each specialization agrees with its classifier key after relabeling. -/
theorem displayed_binding (u v w : Bool) : ∀ i j : Fin 6,
    optionalDisplay u v w i j =
    canonical u v w (relabel u v w i) (relabel u v w j) := by
  cases u <;> cases v <;> cases w <;> decide

/-- Every original realization of any of the eight Profile A sign classes
is qualitatively permanent under the positive-equilibrium premise. -/
theorem qualitatively_permanent (u v w : Bool) {A : Interaction}
    (hA : ∀ i j, RealizesSign (canonical u v w i j) (A i j)) :
    QualitativelyPermanent A := by
  cases h : relative u v w with
  | none =>
    apply ProfileAPermanence.profile_a_qualitatively_permanent A
    intro i j
    simpa only [canonical, h] using hA i j
  | some k =>
    apply ProfileAUVWPermanence.qualitatively_permanent (k := k)
    intro i j
    simpa only [canonical, h] using hA i j

end Maths.SixSpeciesClassification.ProfileAFamily
