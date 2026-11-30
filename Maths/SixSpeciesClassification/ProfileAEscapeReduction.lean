import Maths.SixSpeciesClassification.ProfileANecessaryGuardMass
import Maths.SixSpeciesClassification.ProfileAEscapeTransport
import Maths.SixSpeciesClassification.ProfileACollapseMixture
import Maths.SixSpeciesClassification.AnchoredMixtureExclusion

/-! Reduction of the original universal escape problem to a displayed-coordinate
certificate. The certificate remains an explicit mathematical hypothesis here;
this file does not assert that it exists for every Profile A parameter choice. -/
namespace Maths.SixSpeciesClassification.ProfileAEscapeReduction
open ProfileAFormalFaces ProfileAGlobalMixtures ProfileAEscapeTransport
open ProfileARealization (RealizesCanonical normalizedParameters Interaction State)
open PositiveEquilibriumNormalization
noncomputable section

/-- A weak certificate may vanish at other boundary points. Strictness is needed
only at points with negative growth in row5, which must compensate face27. -/
def CertificateProperty : Prop :=
  ∀ p : ProfileAExclusion.Parameters, ProfileAExclusion.Positive p →
    ∀ beta delta : State,
      ProfileAMatrix.FacePhysical p 27 beta →
      ProfileAMatrix.FacePhysical p 57 delta →
      ProfileAMatrix.growth p beta 2 < 0 →
      ProfileAMatrix.growth p delta 1 < 0 →
      0 < ProfileAMatrix.growth p delta 2 →
      ∃ c : State, (∀ i, 0 ≤ c i) ∧
        (∀ x : State, (∀ i, 0 ≤ x i) →
          (∀ i, x i * ProfileAMatrix.growth p x i = 0) →
          (∃ i, x i = 0) → 0 ≤ ∑ i, c i * ProfileAMatrix.growth p x i) ∧
        (∀ x : State, (∀ i, 0 ≤ x i) →
          (∀ i, x i * ProfileAMatrix.growth p x i = 0) →
          (∃ i, x i = 0) → ProfileAMatrix.growth p x 5 < 0 →
          0 < ∑ i, c i * ProfileAMatrix.growth p x i)

theorem escapes_of_certificate (certificate : CertificateProperty)
    (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) : Escapes B r := by
  classical
  intro w hw hzero htotal
  by_contra! hsaturated
  have hphysical (S : Face) (hpos : 0 < w S) : ProperPhysical B r S := by
    by_contra h
    rw [hzero S h] at hpos
    exact (lt_irrefl 0) hpos
  let p := normalizedParameters B q
  let x := point B r q
  let b := ProfileARowCertificates.maskFace 43
  have hp : ProfileAExclusion.Positive p :=
    (ProfileARealization.normalized_representation B q hB hq).1
  have hbw : 0 < w b :=
    ProfileANecessaryMass.positive_mass43 B r q hB hq heq w hw hzero htotal hsaturated
  have hb : ProfileAMatrix.FacePhysical p 27 (x b) :=
    point_physical27 B r q hB hq heq (hphysical b hbw).2
  have hn (S : Face) (hpos : 0 < w S) (i : Fin 6) : 0 ≤ x S i :=
    point_nonnegative B r q hq S (hphysical S hpos).2 i
  have hstationary (S : Face) (_ : 0 < w S) (i : Fin 6) :
      x S i * ProfileAMatrix.growth p (x S) i = 0 :=
    point_stationary B r q hB hq heq S i
  have hboundary (S : Face) (hpos : 0 < w S) : ∃ i, x S i = 0 :=
    point_boundary B r q S (hphysical S hpos).1
  have hrows : ∀ i, ∑ S, w S * ProfileAMatrix.growth p (x S) i ≤ 0 :=
    saturated_rows B r q hB hq heq w hsaturated
  obtain ⟨d,hdw,hd,hd1,hd2⟩ :=
    ProfileACollapseMixture.exists_negative57 p hp w x hw hn hstationary hrows b hbw hb
  have hb2 : ProfileAMatrix.growth p (x b) 2 < 0 := by
    have h := ProfileANecessaryGuardMass.negative_four_at43
      B r q hB hq heq w hw hzero htotal hsaturated
    have hid := point_growth B r q hB hq heq b 2
    change formalRate B r b 4 = speed B q 4 * ProfileAMatrix.growth p (x b) 2 at hid
    rw [hid] at h
    have hs := speed_positive B q (ProfileARealization.diagonal_negative B hB) hq 4
    by_contra! hn2
    exact (not_lt_of_ge (mul_nonneg hs.le hn2)) h
  obtain ⟨c,hc,hcn,hcs⟩ := certificate p hp (x b) (x d) hb hd hb2 hd1 hd2
  exact AnchoredMixtureExclusion.exclusion w (fun S => ProfileAMatrix.growth p (x S))
    c hw hc hrows 5 b hbw (ProfileARowCollapse.reference_growth5_positive p hp (x b) hb)
    (fun S hS => hcn (x S) (hn S hS) (hstationary S hS) (hboundary S hS))
    (fun S hS hg => hcs (x S) (hn S hS) (hstationary S hS) (hboundary S hS) hg)

theorem permanent_of_certificate (certificate : CertificateProperty)
    (B : Interaction) (r q : State)
    (hB : RealizesCanonical B) (hq : ∀ i, 0 < q i)
    (heq : ∀ i, growth B r q i = 0) : Maths.Counterexample.Permanent B r :=
  permanent_of_escape B r hB (escapes_of_certificate certificate B r q hB hq heq)

end
end Maths.SixSpeciesClassification.ProfileAEscapeReduction
