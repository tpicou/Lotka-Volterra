import Maths.SixSpeciesClassification.BulkDistinctSix
import Maths.SixSpeciesClassification.BulkDistinctScalar

/-! Matrix-level local exclusions for the sixteen optional-input profiles.
Every endpoint uses actual physical selected-face equilibria and the original
positive weights. No scalar-gap or extracted-resident-data premise is present.
Complete sign-class coverage and the dynamical permanence bridge are separate. -/
namespace Maths.SixSpeciesClassification.BulkDistinct

theorem no_saturated_F (z : Parameters) (hz : Positives z)
    (v : ActualCore z) (F : State) (hF : FacePhysical z 50 F)
    (hgain : 0<growth z F 2) (wa wb wc wd wf : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf)
    (hsat : ∀ i : Fin 6, wa*growth z v.A i+wb*growth z v.B i+wc*growth z v.C i+
      wd*growth z v.D i+wf*growth z F i≤0) : False := by
  exact Internal.matrix_F_exclusion z hz (h50_pos z hz) v F hF hgain
    wa wb wc wd wf hwa hwb hwc hwd hwf hsat

theorem no_saturated_E (z : Parameters) (hz : Positives z)
    (v : ActualCore z) (E : State) (hE : FacePhysical z 51 E)
    (hgain : 0<growth z E 2) (wa wb wc wd we : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwe : 0<we)
    (hsat : ∀ i : Fin 6, wa*growth z v.A i+wb*growth z v.B i+wc*growth z v.C i+
      wd*growth z v.D i+we*growth z E i≤0) : False := by
  exact Internal.matrix_E_exclusion z hz (h50_pos z hz) v E hE hgain
    wa wb wc wd we hwa hwb hwc hwd hwe hsat

theorem no_saturated_FE (z : Parameters) (hz : Positives z)
    (v : ActualCore z) (F E : State)
    (hF : FacePhysical z 50 F) (hE : FacePhysical z 51 E)
    (hgain : 0<growth z F 2) (wa wb wc wd wf we : ℝ)
    (hwa : 0<wa) (hwb : 0<wb) (hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf) (hwe : 0<we)
    (hsat : ∀ i : Fin 6, wa*growth z v.A i+wb*growth z v.B i+wc*growth z v.C i+
      wd*growth z v.D i+wf*growth z F i+we*growth z E i≤0) : False := by
  exact Internal.matrix_FE_exclusion z hz (h50_pos z hz) v F E hF hE hgain
    wa wb wc wd wf we hwa hwb hwc hwd hwf hwe hsat

end Maths.SixSpeciesClassification.BulkDistinct
