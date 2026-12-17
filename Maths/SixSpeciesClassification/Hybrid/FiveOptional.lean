import Maths.SixSpeciesClassification.Hybrid.Reducible
import Maths.SixSpeciesClassification.Hybrid.Optional

/-! An isolated padding species grows strictly whenever missing. Thus every
blocked prefix contains it. Erasing it on active supports preserves the
other coordinates' formal equilibrium and growth data, and preserves every
gain. A strict hybrid witness would then give a weak cycle in one facet. -/
namespace Maths.SixSpeciesClassification.Hybrid.Block
open Maths.Counterexample
open RelayChain.Obstructions (Admissible Embeds)
open ProfileAFormalFaces (formalFace formalFace_absent formalFace_unique_of_principal
  formalFace_resident_of_principal)
open ProfileAUVWMixtures (Mask resident)
open CondensedFacetTransport (Realizes signed Normalized)
open CondensedReturns (Display encode mem_display)
open FamilyFaceGeometry (cell coordAt)
noncomputable section

set_option maxHeartbeats 0

theorem erase_isolated (B : Interaction) (r : State) (k : Species)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sink : ∀ i, i ≠ k → B i k = 0) (S : Face) (fs : feasible B r S) :
    feasible B r (S.erase k) ∧ ∀ i, i ≠ k → rate B r (S.erase k) i = rate B r S i := by
  let x := formalFace B r S
  let y : State := fun i => if i = k then 0 else x i
  have same (i : Species) (hi : i ≠ k) : perCapita B r y i = perCapita B r x i := by
    unfold perCapita
    apply congrArg (r i + ·)
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : j = k
    · subst j
      rw [sink i hi, zero_mul, zero_mul]
    · simp only [y,ite_eq_right eq]
  have face : y = formalFace B r (S.erase k) := by
    apply formalFace_unique_of_principal B r principal
    · intro i hi
      by_cases h : i = k
      · simp [y,h]
      · have absent : i ∉ S := fun hS => hi (Finset.mem_erase.mpr ⟨h,hS⟩)
        simp only [y,ite_eq_right h,x,formalFace_absent B r S i absent]
    · intro i mem
      obtain ⟨ne,here⟩ := Finset.mem_erase.mp mem
      exact (same i ne).trans (formalFace_resident_of_principal B r principal S i here)
  constructor
  · intro i mem
    obtain ⟨ne,here⟩ := Finset.mem_erase.mp mem
    rw [← face]
    simpa only [y,ite_eq_right ne] using fs i here
  · intro i hi
    change perCapita B r (formalFace B r (S.erase k)) i = perCapita B r x i
    rw [← face]
    exact same i hi

theorem isolated_in_blocked (B : Interaction) (r q : State) (k : Species)
    (neg : B k k < 0) (source : ∀ j, j ≠ k → B k j = 0)
    (hq : 0 < q k) (eq : perCapita B r q k = 0)
    (P : Face) (blocked : Blocked (feasible B r) (rate B r) P) : k ∈ P := by
  have formula (x : State) : perCapita B r x k = r k + B k k * x k := by
    unfold perCapita
    apply congrArg (r k + ·)
    apply Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    intro j _ ne
    rw [source j ne,zero_mul]
  by_contra absent
  obtain ⟨S,_,missing,_,nonpos⟩ := blocked k absent
  change perCapita B r (formalFace B r S) k ≤ 0 at nonpos
  rw [formula,formalFace_absent B r S k missing,mul_zero,add_zero] at nonpos
  rw [formula] at eq
  exact (add_neg_of_nonpos_of_neg nonpos (mul_neg_of_neg_of_pos neg hq)).ne eq

/-- The relabeling sends mask coordinates to the original species. The
isolated species omitted from the facet need not have the last label. -/
theorem facet_of_marked {B : Interaction} {r : State} {k : Species} {P : Face}
    {σ : Equiv.Perm (Fin 6)} {p : Normalized}
    (d : Display σ B r p) (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (sink : ∀ i, i ≠ k → B i k = 0) (member : k ∈ P)
    (marked : Marked (feasible B r) (rate B r) P) :
    ∃ w, Averaged4eInterpretation.ScenarioFor [] .facet p w := by
  obtain ⟨m,live,step⟩ := marked
  let f : Mask ≃ Face := (encode σ).symm.trans cell
  have mem (s : Mask) (i : Species) : σ i ∈ f s ↔ resident s i = true :=
    mem_display σ s i
  have pos (s : Mask) (i : Species) (absent : resident s i = false) :
      0 < rate B r (f s) (σ i) ↔ 0 < coordAt p s i := d.missing s i absent
  let w : ProfileAUVWInterpretation.Witness :=
    ⟨fun s => ∃ S, m S ∧ f s = S.erase k, fun _ => False, fun i => σ i = k, 0⟩
  have omitted_species (s : Mask) (i : Species) (hs : w.active s) (hi : σ i = k) :
      resident s i = false := by
    obtain ⟨S,_,e⟩ := hs
    apply Bool.eq_false_iff.mpr
    intro hit
    have inc := (mem s i).mpr hit
    rw [e,hi] at inc
    exact Finset.notMem_erase _ _ inc
  obtain ⟨om,hom⟩ := σ.surjective k
  refine ⟨w,{
    existsActive := ?existsActive, activeBound := ?activeBound,
    activePhysical := ?activePhysical, outgoing := ?outgoing,
    incoming := ?incoming, existsChosen := ?existsChosen, chosenBound := ?chosenBound,
    chosenValid := ?chosenValid, compensate := ?compensate,
    hasOmitted := fun _ => ⟨om,hom⟩, omitted := fun _ => omitted_species,
    outerValid := ?outerValid, outerRows := ?outerRows, strictSub := ?strictSub,
    outsideRoots := ?outsideRoots }⟩
  case existsActive =>
    intro _
    obtain ⟨S,hS⟩ := live
    exact ⟨f.symm (S.erase k),S,hS,f.apply_symm_apply _⟩
  case activeBound =>
    intro s hs
    have absent := omitted_species s om hs hom
    change s.val.testBit om.val = false at absent
    by_contra! ge
    have full : ∀ j : Fin 6, (63 : Nat).testBit j.val = true := by decide
    rw [show s.val = 63 by omega, full] at absent
    contradiction
  case activePhysical =>
    intro s hs
    obtain ⟨S,hS,e⟩ := hs
    apply d.realized
    change feasible B r (f s)
    rw [e]
    exact (erase_isolated B r k principal sink S (step S hS).2.2.2.1).1
  case outgoing =>
    intro _ s hs
    obtain ⟨S,hS,e⟩ := hs
    obtain ⟨_,_,inc,fs,T,hT,⟨j,jT,jS⟩,_,_,ft,_,_,enter,leave⟩ := step S hS
    let t := f.symm (T.erase k)
    have et : f t = T.erase k := f.apply_symm_apply _
    have ne : s ≠ t := by
      intro same
      have diff : j ≠ k := fun eq => jS (eq.symm ▸ inc member)
      have hit : j ∈ T.erase k := Finset.mem_erase.mpr ⟨diff,jT⟩
      rw [← et,← same,e] at hit
      exact jS (Finset.mem_erase.mp hit).2
    refine ⟨t,⟨S,hS,e⟩,⟨T,hT,et⟩,ne,?_,?_⟩
    · intro i hti hsi
      have ht := (mem t i).mpr hti
      rw [et] at ht
      obtain ⟨diff,inT⟩ := Finset.mem_erase.mp ht
      have outS : σ i ∉ S := by
        intro hi
        have hit : σ i ∈ f s := e.symm ▸ Finset.mem_erase.mpr ⟨diff,hi⟩
        exact Bool.false_ne_true (hsi.symm.trans ((mem s i).mp hit))
      apply le_of_lt
      apply (pos s i hsi).mp
      rw [e,(erase_isolated B r k principal sink S fs).2 _ diff]
      exact enter _ inT outS
    · intro i hsi hti
      have hs := (mem s i).mpr hsi
      rw [e] at hs
      obtain ⟨diff,inS⟩ := Finset.mem_erase.mp hs
      have outT : σ i ∉ T := by
        intro hi
        have hit : σ i ∈ f t := et.symm ▸ Finset.mem_erase.mpr ⟨diff,hi⟩
        exact Bool.false_ne_true (hti.symm.trans ((mem t i).mp hit))
      apply le_of_not_gt
      intro gain
      have positive := (pos t i hti).mpr gain
      rw [et,(erase_isolated B r k principal sink T ft).2 _ diff] at positive
      exact (leave _ inS outT).not_gt positive
  all_goals simp [w]

/-- Uniform strict hybrid exclusion on any isolated padding that has a
signed embedding into a weakly refuted admissible template. -/
theorem exclusion_of_optional {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) (k : Species) (padK : Supported A ({k}ᶜ))
    {a n M N : Nat} (σ : Equiv.Perm (Fin 6)) (signs : Realizes a n (relabel σ A))
    (sub : Optional.Subpattern a n M N)
    (cycles : GraphDecision.cycleAccepts (signed M N) = true)
    (bad : Optional.Refuted M N) : Singleton.Exclusion A := by
  rintro B same r ⟨q,hq,eq⟩ ⟨P,blocked,marked⟩
  have hb i := (same i i).1.mpr (hn i)
  have emb : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(same i j).2.mp,(same i j).1.mp⟩⟩
  have principal := principal_of_admissible hb
    (RelayChain.Obstructions.admissible_of_embedding emb ha)
  have zero (i j) (h : A i j = 0) : B i j = 0 := by
    apply le_antisymm
    · exact le_of_not_gt fun pos => (ne_of_gt ((same i j).2.mp pos)) h
    · exact le_of_not_gt fun neg => (ne_of_lt ((same i j).1.mp neg)) h
  have source (j) (ne : j ≠ k) : B k j = 0 := by
    apply zero
    by_contra nz
    exact (Finset.mem_compl.mp (padK k j ne.symm nz).1) (Finset.mem_singleton_self k)
  have sink (i) (ne : i ≠ k) : B i k = 0 := by
    apply zero
    by_contra nz
    exact (Finset.mem_compl.mp (padK i k ne nz).2) (Finset.mem_singleton_self k)
  have member := isolated_in_blocked B r q k (hb k) source (hq k) (eq k) P blocked
  have realized : Realizes a n (relabel σ B) := by
    intro i j
    exact ⟨fun z => zero _ _ ((signs i j).1 z),
      fun pos => (same (σ i) (σ j)).2.mpr ((signs i j).2.1 pos),
      fun neg => (same (σ i) (σ j)).1.mpr ((signs i j).2.2 neg)⟩
  obtain ⟨p,sp,d⟩ := CondensedReturns.display σ B r realized
    (Optional.cycle_of_template sub cycles) principal q hq eq
  obtain ⟨w,scenario⟩ := facet_of_marked d principal sink member marked
  exact Optional.facets sub bad _ (CondensedFacetRules.valid a n p d.good sp w scenario)

def FiveAssignments (hosts : List (Nat × Nat)) : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0), Criterion (graph A hn) →
    ∀ k : Species, Supported A ({k}ᶜ) → StrongOn A ({k}ᶜ) →
      ∃ h ∈ hosts, ∃ a n : Nat, ∃ σ : Equiv.Perm (Fin 6),
        Realizes a n (relabel σ A) ∧ Optional.Subpattern a n h.1 h.2

theorem five_of_optional {hosts : List (Nat × Nat)} (assign : FiveAssignments hosts)
    (checked : ∀ h ∈ hosts, GraphDecision.cycleAccepts (signed h.1 h.2) = true ∧
      Optional.Refuted h.1 h.2) : FiveExclusion := by
  intro A hn hc k padK strong
  obtain ⟨h,mem,_,_,σ,signs,sub⟩ := assign A hn hc k padK strong
  exact exclusion_of_optional hn hc.1 k padK σ signs sub (checked h mem).1 (checked h mem).2

open Lean Elab Command in
run_cmd do
  for decl in #[``erase_isolated, ``isolated_in_blocked, ``facet_of_marked,
      ``exclusion_of_optional, ``five_of_optional] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Block
