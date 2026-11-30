import Maths.SixSpeciesClassification.ProfileACompensationRules
import Mathlib.Tactic.Sat.FromLRAT

/-! Actual weak invasion graph. Empty support and pure-loss pairs are included.
These definitions make no dynamical endpoint or recurrence assertion. -/
namespace Maths.SixSpeciesClassification.ProfileAProperGraphCommon
open ProfileARealization ProfileAFormalFaces ProfileARowCertificates
  ProfileACompensationRules PositiveEquilibriumNormalization
noncomputable section

def WeakEdge (B : Interaction) (r : State) (s t : Nat) : Prop :=
  s ≠ t ∧
  (∀ i : Fin 6, i ∈ maskFace t → i ∉ maskFace s → 0 ≤ Rate B r s i) ∧
  (∀ i : Fin 6, i ∈ maskFace s → i ∉ maskFace t → Rate B r t i ≤ 0)

def ActualEdge (B : Interaction) (r : State) (active : Nat → Prop) (s t : Nat) :=
  active s ∧ active t ∧ WeakEdge B r s t

/-- Every nonempty collection of physical vertices in a coordinate facet
contains a sink for the restricted weak graph. -/
def FacetSinks (B : Interaction) (r : State) : Prop :=
  ∀ (omitted : Fin 6) (active : Nat → Prop),
    (∀ s, active s → s < 64) → (∀ s, active s → ¬ ProfileACanonical.present s omitted) →
    (∃ s, active s) → (∀ s, active s → Physical B r s) →
    ∃ s, active s ∧ ∀ t, active t → ¬ WeakEdge B r s t

def valuation (B : Interaction) (r : State) (active : Nat → Prop) : Sat.Valuation :=
  fun n => if n < 384 then 0 < Rate B r (n / 6) ⟨n % 6, Nat.mod_lt _ (by decide)⟩
  else if n < 768 then Rate B r ((n-384) / 6) ⟨(n-384) % 6, Nat.mod_lt _ (by decide)⟩ < 0
  else if n < 832 then Physical B r (n-768)
  else if n < 896 then active (n-832)
  else ActualEdge B r active ((n-896) / 64) ((n-896) % 64)

theorem satisfy_one (v : Sat.Valuation) (c : Sat.Clause) (h : v.satisfies c) :
    v.satisfies_fmla (Sat.Fmla.one c) :=
  ⟨fun d hc => by have he : d = c := List.mem_singleton.mp hc; exact he ▸ h⟩

theorem satisfy_and (v : Sat.Valuation) (f g : Sat.Fmla)
    (hf : v.satisfies_fmla f) (hg : v.satisfies_fmla g) :
    v.satisfies_fmla (Sat.Fmla.and f g) :=
  ⟨fun c hc => (List.mem_append.mp hc).elim (hf.prop c) (hg.prop c)⟩

end
end Maths.SixSpeciesClassification.ProfileAProperGraphCommon
