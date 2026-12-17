import Maths.SixSpeciesClassification.Hybrid.LastThreeGlue

/-! Separate the original determinant arithmetic from the two remaining
dynamical tests. A proof for one valuation of the earlier variables is
required, including simultaneous principal and column links. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v u : Nat → Prop}

open Coverage.Points (Key)

def Arithmetic (k : Key) (table : MinorLinks.Dictionary) (cs : Clauses) : Prop :=
  ∀ (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ),
    (∀ i, B i i < 0) → WallOptional.Fits k B → PrincipalGrowth.PrincipalPositive 6 (-B) →
    (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
    Evidence B r a w →
    ∃ v, (∀ n < 60501, v n ↔ primary B r a w n) ∧ MinorLinks.Binds table v B r ∧ All v cs

def Tests (k : Key) (table : MinorLinks.Dictionary) (first : Nat) (cs : Clauses) : Prop :=
  ∀ (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ) (v : Nat → Prop),
    (∀ i, B i i < 0) → WallOptional.Fits k B → PrincipalGrowth.PrincipalPositive 6 (-B) →
    (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
    Evidence B r a w → Primaries B r a w v → MinorLinks.Binds table v B r →
    ∃ u, (∀ n < first, u n ↔ v n) ∧ All u cs

theorem remaining_of_tests {k : Key} {table : MinorLinks.Dictionary} {first : Nat}
    {arithmetic tests rest : Clauses}
    (bound : (arithmetic.all fun c => c.all fun l => decide (l.1 < first)) = true)
    (large : 60501 ≤ first)
    (combine : ∀ {v}, All v arithmetic → All v tests → All v rest)
    (h : Arithmetic k table arithmetic) (extra : Tests k table first tests) :
    Remaining k rest := by
  intro B r a w diag fit pp eq e
  obtain ⟨v,agree,bind,sat⟩ := h B r a w diag fit pp eq e
  obtain ⟨u,keep,ok⟩ := extra B r a w v diag fit pp eq e ((primaries pp).of_agree agree) bind
  exact ⟨u,fun n hn => (keep n (lt_of_lt_of_le hn large)).trans (agree n hn),
    combine (preserve keep (bounded_of_all bound) sat) ok⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``remaining_of_tests] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
