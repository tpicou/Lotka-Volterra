import Maths.SixSpeciesClassification.Hybrid.WallPortfolio
import Maths.SixSpeciesClassification.Hybrid.WallOptional
import Maths.SixSpeciesClassification.SaturatedCompensation

/-! The two real alternatives behind the portfolio test. The top
alternative includes an actual probability vector, a nontrivial
strong component and compensation for every strictly positive invasion.
No lower bound on a nonzero determinant or invasion rate is required. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallInput
open Maths.Counterexample Relation
open CondensedFacetTransport (Realizes signed)
open ProfileAFormalFaces (formalFace_unique_of_principal)
open Coverage.Points (Key)
open WallPortfolio (visible)
noncomputable section

/-- Positive-weight supports can be joined through additional vertices
of the same visible graph. Intervening vertices may have weight zero. -/
def Compensated (B : Interaction) (r : State) : Prop :=
  let R := Edge (fun S => feasible B r S ∧ visible B r S) (rate B r)
  ∃ (w : Hybrid.Face → ℝ) (base other : Hybrid.Face),
    (∀ S, 0 ≤ w S) ∧ (∑ S, w S = 1) ∧
    0 < w base ∧ 0 < w other ∧ base ≠ other ∧
    (∀ S, 0 < w S → feasible B r S ∧ visible B r S ∧ S ≠ Finset.univ ∧
      ReflTransGen R base S ∧ ReflTransGen R S base) ∧
    (∀ i : Species, (∑ S, w S * rate B r S i) ≤ 0) ∧
    ∀ S, 0 < w S → ∀ i, 0 < rate B r S i → ∃ T, 0 < w T ∧ rate B r T i < 0

theorem compensated (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (law : WallLocalization.SaturatedFamily B r (visible B r)) :
    Compensated B r := by
  obtain ⟨q,hq,zero⟩ := eq
  have full := formalFace_unique_of_principal B r principal Finset.univ q
    (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => zero i)
  have outer : feasible B r Finset.univ := by
    intro i _
    rw [← full]
    exact hq i
  obtain ⟨root,w,nn,total,eligible,mean⟩ := law
  have compensate (S : Hybrid.Face) (hs : 0 < w S) (i : Species) (pos : 0 < rate B r S i) :
      ∃ T, 0 < w T ∧ rate B r T i < 0 :=
    SaturatedCompensation.exists_negative_of_positive_weighted_rate w
      (fun T => rate B r T i) nn (mean i) S hs pos
  obtain ⟨base,hb⟩ : ∃ S, 0 < w S := by
    by_contra! no
    have le : ∑ S, w S ≤ 0 := Finset.sum_nonpos fun S _ => no S
    rw [total] at le
    exact one_pos.not_ge le
  obtain ⟨feas,_,proper,fromRoot,toRoot⟩ := eligible base hb
  obtain ⟨i,_,_,pos⟩ := subface_invader_of_principal B r principal _ _ outer feas
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,proper⟩)
  obtain ⟨other,ho,neg⟩ := compensate base hb i pos
  have diff : base ≠ other := by
    rintro rfl
    exact pos.not_ge neg.le
  refine ⟨w,base,other,nn,total,hb,ho,diff,?_,mean,compensate⟩
  intro S hs
  obtain ⟨valid,vis,sub,fwd,back⟩ := eligible S hs
  exact ⟨valid,vis,sub,toRoot.trans fwd,back.trans fromRoot⟩

/-- The proper-face branch asks for acyclicity only on supports missing
a common species. The other branch rules out compensated mixtures. -/
def Required (k : Key) : Prop :=
  ∀ (B : Interaction) (r : State), (∀ i, B i i < 0) → WallOptional.Fits k B →
    PrincipalGrowth.PrincipalPositive 6 (-B) →
    (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
    WallFacet.ProperAcyclic B r (visible B r) ∧ ¬ Compensated B r

theorem of_subpattern {k : Key} {a n : Nat} (sub : Optional.Subpattern a n k.1 k.2)
    (cycles : GraphDecision.cycleAccepts (signed k.1 k.2) = true)
    (exclude : Required k) (B : Interaction) (signs : Realizes a n B) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  intro C same r eq
  have realC : Realizes a n C := by
    intro i j
    have h := same i j
    refine ⟨?_,fun p => h.2.mpr ((signs i j).2.1 p),fun p => h.1.mpr ((signs i j).2.2 p)⟩
    intro zero
    rw [(signs i j).1 zero] at h
    exact le_antisymm (le_of_not_gt (mt h.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt h.1.mp (lt_irrefl _)))
  have diag : ∀ i, C i i < 0 := CondensedFacetTransport.diagonal realC
  have adm : RelayChain.Obstructions.Admissible (graph C diag) :=
    CondensedFacetTransport.admissible realC (Optional.cycle_of_template sub cycles)
  have fit : WallOptional.Fits k C := by
    intro i j
    rcases sub i j with zero | kept
    · exact Or.inl ((realC i j).1 zero)
    · exact Or.inr (kept ▸ realC i j)
  have principal := principal_of_admissible diag adm
  obtain ⟨acyclic,none⟩ := exclude C r diag fit principal eq
  exact WallPortfolio.permanent diag adm r acyclic
    (fun law => none (compensated C r principal eq law))

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``Compensated,``compensated,``Required,``of_subpattern] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallInput
