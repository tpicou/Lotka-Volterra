import Maths.SixSpeciesClassification.CondensedReturnEnvelope

/-! For a row, a labelling, a realization and a positive equilibrium, use
the same records on every compact invariant boundary set in every box. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores CondensedFacetTransport
open Set Relation
open CompactBoxFlow (Box)

def HasPositiveEquilibrium (B : Interaction) (r : State) : Prop :=
  ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0

def AllReturns (e : Entry) (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) : Prop :=
  ∀ {U : State} {model : CompactBoxFlow.Model (vectorField B r) U}
    (D : Data B r U model) (L : Set (Box U)), (∀ x ∈ L, ∃ i, x.val i = 0) →
      Coverage e.records σ B r (connection D L)

def Decomposition (e : Entry) (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U) : Prop :=
  ∃ D : Data B r U model, Endpoints D ∧ EndpointRates D ∧
    ∀ L : Set (Box U), IsCompact L → model.flow 1 '' L = L →
      (∀ x ∈ L, ∃ i, x.val i = 0) →
        Localization D L ∧ Coverage e.records σ B r (connection D L) ∧ Located e σ D L

structure ReturnFlow (e : Entry) (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) : Prop where
  global_positive : ∀ z : State, (∀ i, 0 < z i) →
    ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧ ∀ t ≥ 0, ∀ i, 0 < x t i
  all_returns : AllReturns e σ B r
  absorbing : ∃ U : State, (∀ i, 0 < U i) ∧ ∃ model : CompactBoxFlow.Model (vectorField B r) U,
    ProfileAPermanenceCriterion.Absorbs B r U model ∧ Decomposition e σ B r U model
  every_box : ∀ U : State, (∀ i, 0 < U i) →
    ∀ model : CompactBoxFlow.Model (vectorField B r) U, Decomposition e σ B r U model

theorem return_flow {e : Entry} {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State}
    (facets : CondensedCatalogue.Verified CondensedCatalogue.keys)
    (key : e.key ∈ CondensedCatalogue.keys) (ok : e.valid = true)
    (checked : Refuted e.key.1 e.key.2 e.records)
    (signs : Realizes e.key.1 e.key.2 (relabel σ B)) (equilibrium : HasPositiveEquilibrium B r) :
    ReturnFlow e σ B r := by
  have member : CondensedCatalogue.Member B := ⟨e.key,key,σ,signs⟩
  have flow := facets.boundary_flow B member r equilibrium
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨hn,ha,_⟩ := facets.facts member r q hq eq
  have principal := principal_of_admissible hn ha
  obtain ⟨p,signs',d⟩ := display σ B r signs (facets.lookup e.key key).2 principal q hq eq
  have cover : AllReturns e σ B r := by
    intro U model D L boundary
    exact actual_coverage d signs' checked (endpoint_rates principal D) boundary
  have extend (U) (model : CompactBoxFlow.Model (vectorField B r) U)
      (decomp : ResidentDecomposition B r U model) : Decomposition e σ B r U model := by
    obtain ⟨D,ends,rates,loc⟩ := decomp
    refine ⟨D,ends,rates,?_⟩
    intro L compact inv boundary
    have c := cover D L boundary
    have l := loc L compact inv boundary
    exact ⟨l,c,c.located ok l⟩
  obtain ⟨U,hU,model,absorbs,cores⟩ := flow.absorbing
  exact ⟨flow.global_positive,cover,⟨U,hU,model,absorbs,extend _ _ cores⟩,
    fun V hV m => extend V m (flow.every_box V hV m)⟩

end Maths.SixSpeciesClassification.CondensedReturns
