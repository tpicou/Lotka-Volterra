import Maths.SixSpeciesClassification.MomentDomains
import Maths.SixSpeciesClassification.InitialCertificateRows

/-! Occupied faces of both laws in a failing realization satisfy the same
finite selection tests, even though their masses and their exact lists of
occupied faces can differ. A domain witness includes the checked traces
and the proof that every surviving first law has a second-law obstruction. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
open Maths.Counterexample CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)

/-- The finite obligations range over true-sign candidates for one entry.
Each candidate may use a different list of support families. -/
def Covered (e : Entry) : Prop :=
  ∃ D : Domain, D.batch.key = e.key ∧
    ∀ ds : List Record, ds ≠ [] → ds.Sublist e.records →
      (∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) → ClosedSigns e ds →
      Covers D (CondensedReturns.combine ds)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State}
  {d : Record} {ss : List Mask} {f : Family}

/-- A marked gain must be offset by negative growth at another occupied
support. At that support the species is absent and the gain bit is unset. -/
theorem possible_of_mass (v : LocalMixture σ B r d)
    (agree : d.agrees (positive σ B r))
    (mass : ∀ s, s ∈ ss ↔ 0 < v.w s) : Possible d ss := by
  obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
    (by rw [v.mass]; exact zero_lt_one)
  refine ⟨?_,fun t ht => v.inside t ((mass t).mp ht),?_⟩
  · exact List.ne_nil_of_mem ((mass s).mpr hs)
  intro u hu i absent gain
  obtain ⟨t,ht,loss⟩ := v.compensate u ((mass u).mp hu) i ((agree u i absent).1 gain)
  have out : resident t i = false := by
    cases h : resident t i with
    | false => rfl
    | true => exact (loss.ne (v.resident_zero t ht i h)).elim
  refine ⟨t,(mass t).mpr ht,out,?_⟩
  cases h : marked d.high t i with
  | false => rfl
  | true => exact (loss.not_ge ((agree t i out).1 h).le).elim

theorem Matches.fits (matchF : Matches d ss f) (w : WeightedFaces σ B r)
    (agree : d.agrees (positive σ B r))
    (mass : ∀ s, s ∈ ss ↔ 0 < w.w s) : Fits w f := by
  obtain ⟨zero,faces,bits⟩ := matchF
  refine ⟨fun s => (faces s).trans (mass s),?_,?_,?_⟩
  · intro s hs i high
    obtain ⟨absent,hit⟩ := (bits s ((faces s).mp hs) i).1 high
    exact (agree s i absent).1 hit
  · intro s hs i low
    obtain ⟨absent,hit⟩ := (bits s ((faces s).mp hs) i).2 low
    exact le_of_not_gt ((agree s i absent).2 hit)
  · intro i impossible
    simp [zero,resident] at impossible

/-- Select one list before receiving any law. Direct contradictions are
retained as an alternative through `Listed`. -/
theorem Covers.lists {D : Domain} (cover : Covers D d)
    (agree : d.agrees (positive σ B r)) :
    ∃ gs ∈ D.candidates, ∀ v : LocalMixture σ B r d,
      Listed v.toWeightedFaces D.certificates gs := by
  classical
  obtain ⟨gs,hg,select⟩ := cover
  refine ⟨gs,hg,?_⟩
  intro v
  let ss := (List.finRange 64).filter fun s => decide (0 < v.w s)
  have mass (s : Mask) : s ∈ ss ↔ 0 < v.w s := by simp [ss]
  rcases select ss (possible_of_mass v agree mass) with
    ⟨f,hf,fit⟩ | ⟨c,hc,fit⟩
  · exact Or.inl ⟨f,hf,fit.fits v.toWeightedFaces agree mass⟩
  · exact Or.inr ⟨c,hc,fit.fits v.toWeightedFaces agree mass⟩

/-- The same list works for the first law and every anchor-specific second
law. Its choice depends only on the record and the sign domain. -/
theorem Covers.excludes {D : Domain} (cover : Covers D d)
    (signed : Realizes D.batch.key.1 D.batch.key.2 (relabel σ B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (laws : ∀ s, 0 < v.w s → ∃ t : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r t.w i = 0) : False := by
  obtain ⟨gs,hg,listed⟩ := cover.lists agree
  refine D.excludes v.toWeightedFaces gs hg signed (listed v) ?_
  intro s hs
  obtain ⟨t,zero⟩ := laws s hs
  exact ⟨t.toWeightedFaces,listed t,zero⟩

theorem permanent_of_refutations {es : List Entry}
    (facets : CondensedCatalogue.Verified (es.map Entry.key))
    (returns : Verified es) (valid : es.all Entry.valid = true)
    (checked : ∀ e ∈ es, Covered e)
    (A : Interaction) (member : ∃ k ∈ es.map Entry.key, ∃ σ, Realizes k.1 k.2 (relabel σ A)) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  obtain ⟨k,hk,σ,matchA⟩ := member
  obtain ⟨facet,cycles⟩ := facets.lookup k hk
  apply InitialCertificateRows.transport matchA cycles
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hk
  obtain ⟨D,key,cover⟩ := checked e mem
  refine qualitative_of_joint_exclusion e facet cycles (returns.lookup e mem)
    (List.all_eq_true.mp valid e mem) ?_ _ matchA
  intro B r _ realized _ _ _ ds ne sub pairs closed agree v laws
  refine (cover ds ne sub pairs closed).excludes ?_ agree v laws
  rw [key]
  exact realized

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``possible_of_mass, ``Matches.fits, ``Covers.lists, ``Covers.excludes,
      ``permanent_of_refutations] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
