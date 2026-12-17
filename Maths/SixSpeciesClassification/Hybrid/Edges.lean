import Maths.SixSpeciesClassification.Hybrid.Prefix
import Maths.SixSpeciesClassification.ProfileAAmbientConnections
import Maths.SixSpeciesClassification.ResidentStrictGain
import Maths.SixSpeciesClassification.ProfileAStateSupport
import Maths.SixSpeciesClassification.ProfileAUVWBasis

/-! Complete trajectories in the original coordinates give the strict
source signs required by Hybrid.Edge. Only species actually gained along
the connection need strict invasion. Other rates are allowed to vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid

open Maths.Counterexample
open Set Filter Topology
open CompactBoxFlow (Box)
open ProfileARowCertificates (maskFace)
open ProfileAFormalFaces (formalFace formalRate)
open ProfileAAmbientConnections (Patch)
noncomputable section

abbrev feasible (B : Interaction) (r : State) (S : Face) : Prop :=
  ∀ i ∈ S, 0 < formalFace B r S i

abbrev rate (B : Interaction) (r : State) : Face → Species → ℝ :=
  formalRate B r

/-- A species that is absent from the past core but present on the
complete orbit has strictly positive invasion rate at that core. -/
theorem source_gain_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (path : ℝ → Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (a : Fin 64) (past : Tendsto path atBot (𝓝ˢ (D.carrier a)))
    (i : Species) (missing : i ∉ maskFace a.val) (present : 0 < (path 0).val i) :
    0 < rate B r (maskFace a.val) i := by
  have keep (t : ℝ) (ht : 0 ≤ t) :
      MapsTo (model.flow t) (D.carrier a) (D.carrier a) := by
    intro x hx
    exact (D.invariant a) t ht ▸ mem_image_of_mem (model.flow t) hx
  exact ResidentStrictGain.strict_source B r U principal model
    (maskFace a.val) (D.carrier a) (D.compact a) keep
    (fun z hz => (D.exact_support a z hz).1)
    (fun z hz => (D.exact_support a z hz).2)
    path complete past i missing present

/-- The limits provide nonempty cores, so eligibility already guarantees
feasibility and properness of the two supports. -/
theorem endpoint_of_patch (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (path : ℝ → Box U)
    (a : Fin 64) {l : Filter ℝ} [l.NeBot]
    (approach : Tendsto path l (𝓝ˢ (D.carrier a))) :
    feasible B r (maskFace a.val) ∧ maskFace a.val ≠ Finset.univ := by
  obtain ⟨proper,physical⟩ :=
    D.eligible a (CompactSetApproach.nonempty_of_approach path (D.carrier a) approach)
  refine ⟨physical,?_⟩
  intro full
  have last : maskFace (63 : Fin 64).val = Finset.univ := by decide
  have eq : a = 63 := ProfileAStateSupport.maskFace_injective (full.trans last.symm)
  exact proper.ne (congrArg Fin.val eq)

/-- Every distinct pair of approached resident cores gives a strict-gain,
weak-loss edge. No uniform lower bound on the invading rates is used. -/
theorem edge_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (path : ℝ → Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (a b : Fin 64) (past : Tendsto path atBot (𝓝ˢ (D.carrier a)))
    (future : Tendsto path atTop (𝓝ˢ (D.carrier b))) (different : a ≠ b) :
    Edge (feasible B r) (rate B r) (maskFace a.val) (maskFace b.val) := by
  obtain ⟨physA,properA⟩ := endpoint_of_patch B r U model D path a past
  obtain ⟨physB,properB⟩ := endpoint_of_patch B r U model D path b future
  have distinct : maskFace a.val ≠ maskFace b.val :=
    fun eq => different (ProfileAStateSupport.maskFace_injective eq)
  have weak := (ProfileAAmbientConnections.connection_of_patch B r U principal model D
    path complete a b past future).2 different
  refine ⟨distinct,physA,physB,properA,properB,?_,weak.2.2⟩
  intro i gained missing
  have present := ResidentCoreConnection.positive_of_resident_limit B r U model path
    complete future i (fun z hz => (D.exact_support b z hz).1 i gained) 0
  exact source_gain_of_patch B r U principal model D path complete a past i missing present

theorem connection_of_patch (B : Interaction) (r U : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (ProfileACompactFlow.vectorField B r) U)
    (D : Patch B r U model) (path : ℝ → Box U)
    (complete : ∀ t s, 0 ≤ s → model.flow s (path t) = path (t+s))
    (a b : Fin 64) (past : Tendsto path atBot (𝓝ˢ (D.carrier a)))
    (future : Tendsto path atTop (𝓝ˢ (D.carrier b))) :
    (a = b → path 0 ∈ D.carrier a) ∧
    (a ≠ b → Edge (feasible B r) (rate B r) (maskFace a.val) (maskFace b.val)) :=
  ⟨(ProfileAAmbientConnections.connection_of_patch B r U principal model D
      path complete a b past future).1,
    edge_of_patch B r U principal model D path complete a b past future⟩

/-- The strict-invader alternative applies to every pair of nested
feasible supports. It does not require a gap for all outsiders. -/
theorem subface_invader_of_principal (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) :
    SubfaceInvader (feasible B r) (rate B r) := by
  intro S T positive _ sub
  exact ProfileAUVWBasis.invader_of_subset B principal r T S sub positive

theorem noHybrid_of_principal_no_marked (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (excluded : ¬ ∃ P, Blocked (feasible B r) (rate B r) P ∧
      Marked (feasible B r) (rate B r) P) :
    NoHybrid (feasible B r) (rate B r) :=
  noHybrid_of_no_marked _ _ (subface_invader_of_principal B r principal) excluded

end

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``source_gain_of_patch, ``endpoint_of_patch, ``edge_of_patch,
      ``connection_of_patch, ``subface_invader_of_principal,
      ``noHybrid_of_principal_no_marked] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid
