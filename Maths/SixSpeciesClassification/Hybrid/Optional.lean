import Maths.SixSpeciesClassification.JointCriterion
import Maths.SixSpeciesClassification.InitialCertificateRows

/-! A common weak-cycle refutation for every signed subpattern of a template.
Only a growth difference or the diagonal term can trigger a row comparison.
All other terms may serve as witnesses, even when the template allows
their coefficients to vanish. -/

namespace Maths.SixSpeciesClassification.Hybrid.Optional

open Maths.Counterexample
open FamilyFaceOrders (termCode)
open ProfileAUVWMixtures (Mask)
open AveragedFamilyClauses (Check holds code valuation satisfies_of_checked)
open ProfileAUVWClauses (dimacs)
open CondensedFacetRules (pattern literals)
open CondensedFacetTransport (Realizes signed)
open CondensedReturns (Record Entry)

/-- Masks use bit 6*j+i for the edge from j to i. The pattern function
sets the diagonal to minus irrespective of either mask. -/
def Subpattern (a n A N : Nat) : Prop :=
  ∀ i j, pattern a n i j = 0 ∨ pattern a n i j = pattern A N i j

def fits (a n A N : Nat) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    decide (pattern a n i j = 0 ∨ pattern a n i j = pattern A N i j)

theorem fits_iff (a n A N : Nat) : fits a n A N = true ↔ Subpattern a n A N := by
  simp only [fits, Subpattern, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]

/-- Term zero is the growth difference. For all other terms the source
index is exactly the one used by FamilyFaceOrders.termCode. -/
def fixedTrigger : Check → Bool
  | .row i _ _ _ _ k => decide (k.val = 0 ∨ Fin.ofNat 6 (k.val-1) = i)
  | _ => true

def usable (r : Check) : Bool :=
  (CondensedFacetRules.usable r && CondensedReturns.usable [] (.base r)) && fixedTrigger r

def Valid (A N : Nat) (v : Nat → Prop) : Prop :=
  ¬ v 8193 ∧ ∀ r, usable r = true → ∃ l ∈ literals A N r, holds v l

def Refuted (A N : Nat) : Prop := ∀ v, ¬ Valid A N v

section Transfer
variable {a n A N : Nat} {v : Nat → Prop}

private theorem fixed_code (a n A N : Nat) (i : Fin 6) (s t : Mask) (on rev : Bool) (k : Fin 7)
    (fixed : fixedTrigger (.row i s t on rev k) = true) :
    termCode (pattern a n) i s t rev k = termCode (pattern A N) i s t rev k := by
  change decide (k.val = 0 ∨ Fin.ofNat 6 (k.val-1) = i) = true at fixed
  have hk : k.val = 0 ∨ Fin.ofNat 6 (k.val-1) = i := of_decide_eq_true fixed
  by_cases z : k.val = 0
  · simp [termCode,z]
  · have same : pattern a n i (Fin.ofNat 6 (k.val-1)) =
        pattern A N i (Fin.ofNat 6 (k.val-1)) := by
      rw [hk.resolve_left z]
      simp [pattern]
    simp only [termCode,z,ite_false,same]

/-- A potential witness is unchanged, or it has the always-false code
in the smaller pattern. No truth value for a deleted term is assumed. -/
private theorem witness_code (sub : Subpattern a n A N)
    (i : Fin 6) (s t : Mask) (rev : Bool) (k : Fin 7) :
    termCode (pattern a n) i s t rev k = 8193 ∨
    termCode (pattern a n) i s t rev k = termCode (pattern A N) i s t rev k := by
  by_cases z : k.val = 0
  · exact Or.inr (by simp [termCode,z])
  rcases sub i (Fin.ofNat 6 (k.val-1)) with absent | same
  · left
    have zero_one : (0 : ProfileACanonical.ArcSign) ≠ 1 := by decide
    have zero_two : (0 : ProfileACanonical.ArcSign) ≠ 2 := by decide
    simp only [termCode,z,ite_false,absent,zero_one,zero_two]
  · right
    simp only [termCode,z,ite_false,same]

theorem clause_of_subpattern (sub : Subpattern a n A N) (bottom : ¬ v 8193)
    (r : Check) (fixed : fixedTrigger r = true)
    (h : ∃ l ∈ literals a n r, holds v l) :
    ∃ l ∈ literals A N r, holds v l := by
  cases r with
  | common rule | asymm d i s t | between d i s t u | trans d i s t u => exact h
  | row i s t on rev k =>
    obtain ⟨l,mem,hit⟩ := h
    refine ⟨l,?_,hit⟩
    simp only [literals,List.mem_cons] at mem ⊢
    rcases mem with eq | tail
    · exact Or.inl (eq.trans (congrArg (fun c : Nat => (c,false))
        (fixed_code a n A N i s t on rev k fixed)))
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp tail
      rcases witness_code sub i s t (!rev) j with gone | same
      · change v (termCode (pattern a n) i s t (!rev) j) at hit
        rw [gone] at hit
        exact False.elim (bottom hit)
      · exact Or.inr (List.mem_ofFn.mpr ⟨j,congrArg (fun c : Nat => (c,true)) same.symm⟩)

theorem valid_of_facet (sub : Subpattern a n A N)
    (h : CondensedFacetRules.Valid a n v) : Valid A N v := by
  refine ⟨h.1,fun r ok => ?_⟩
  obtain ⟨both,fixed⟩ := Bool.and_eq_true_iff.mp ok
  exact clause_of_subpattern sub h.1 r fixed (h.2 r (Bool.and_eq_true_iff.mp both).1)

theorem valid_of_return (sub : Subpattern a n A N) {rs : List Record}
    (h : CondensedReturns.Valid a n rs v) : Valid A N v := by
  refine ⟨h.1,fun r ok => ?_⟩
  obtain ⟨both,fixed⟩ := Bool.and_eq_true_iff.mp ok
  have base := (Bool.and_eq_true_iff.mp both).2
  have ok' : CondensedReturns.usable rs (.base r) = true := by
    cases r <;> exact base
  exact clause_of_subpattern sub h.1 r fixed (h.2 (.base r) ok')

theorem facets (sub : Subpattern a n A N) (bad : Refuted A N) :
    ∀ v, ¬ CondensedFacetRules.Valid a n v :=
  fun v h => bad v (valid_of_facet sub h)

theorem returns (sub : Subpattern a n A N) (bad : Refuted A N) (rs : List Record) :
    CondensedReturns.Refuted a n rs :=
  fun v h => bad v (valid_of_return sub h)

end Transfer

/-! The same clause-witness format as the proper-facet checker. The
extra Boolean tests are part of every leaf proof. -/

def checked (A N : Nat) (r : Check) (c : Sat.Clause) :=
  usable r && (literals A N r).all
    (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def Sound (A N : Nat) (f : Sat.Fmla) :=
  ∀ v, Valid A N v → (valuation v).satisfies_fmla f

theorem leaf (A N : Nat) (r : Check) (c : Sat.Clause) (ok : checked A N r c = true) :
    Sound A N (Sat.Fmla.one c) := by
  intro v h
  obtain ⟨allowed,subset⟩ := Bool.and_eq_true_iff.mp ok
  exact satisfies_of_checked v h.1 _ c subset (h.2 r allowed)

theorem conjunction (A N : Nat) (f g : Sat.Fmla) (a : Sound A N f) (b : Sound A N g) :
    Sound A N (Sat.Fmla.and f g) :=
  fun v h => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v h) (b v h)

theorem refute (A N : Nat) (f : Sat.Fmla) (proof : f.proof Sat.Clause.nil)
    (bound : Sound A N f) : Refuted A N :=
  fun v h => proof _ (bound v h)

open Lean Elab Command Meta in
elab "optional_cycle_refutation " n:ident arcs:num neg:num cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let specialize (c : Name) := mkApp2 (mkConst c) (mkNatLit arcs.getNat) (mkNatLit neg.getNat)
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (specialize ``leaf)
      (specialize ``conjunction) (specialize ``Sound) (specialize ``refute) ``AveragedFamilyClauses.decodeCheck

section Permanence
open CondensedReturns (encode combine_scope)
variable {a n A N : Nat}

private noncomputable def canonical (a n : Nat) : Interaction :=
  fun i j => (signed a n i j : ℝ)

private theorem diagonal (a n : Nat) (i : Fin 6) : canonical a n i i < 0 := by
  norm_num [canonical,signed,pattern]

/-- Every simple cycle in the smaller pattern has the same signs in the
template. This uses only the graph-theoretic deletion property. -/
theorem cycle_of_template (sub : Subpattern a n A N)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true) :
    GraphDecision.cycleAccepts (signed a n) = true := by
  have transfer (x y : Nat) := GraphDecision.cycleAccepts_iff (signed x y)
    (canonical x y) (diagonal x y) (fun _ _ => ⟨Iff.rfl,Iff.rfl⟩)
  apply (transfer a n).mpr
  refine RelayChain.Obstructions.admissible_of_embedding ?_ ((transfer A N).mp cycles)
  refine ⟨(Equiv.refl (Fin 6)).toEmbedding,?_⟩
  change ∀ i j : Fin 6, i ≠ j →
    (0 < canonical a n i j → 0 < canonical A N i j) ∧
    (canonical a n i j < 0 → canonical A N i j < 0)
  intro i j _
  rcases sub i j with absent | same
  · have zero : canonical a n i j = 0 := by norm_num [canonical,signed,absent]
    simp [zero]
  · have equal : canonical a n i j = canonical A N i j := by
      simp only [canonical,signed,same]
    simp [equal]

/-- A single support mask for the nonempty record interface. The return
refutation works with every list of records, including this one. -/
def singleton : Record := ⟨2,0,0⟩

private theorem contains_only : ∀ s : Mask, singleton.contains s → s = 1 := by
  unfold CondensedReturns.Record.contains singleton
  decide +kernel

private theorem valid_singleton (a n : Nat) :
    (⟨(a,n),[singleton]⟩ : Entry).valid = true := by
  change (⟨(0,0),[singleton]⟩ : Entry).valid = true
  decide +kernel

/-- Applies to every signed subpattern, whether or not it is strongly
connected. The only finite proofs about the template are its cycle test
and one refutation of the common weak-cycle clauses. -/
theorem permanent_of_subpattern (sub : Subpattern a n A N)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Refuted A N) (B : Interaction) (signs : Realizes a n B) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  refine CondensedReturns.qualitative_of_joint_exclusion ⟨(a,n),[singleton]⟩
    (facets sub bad) (cycle_of_template sub cycles) (returns sub bad [singleton])
    (valid_singleton a n) ?_ B signs
  intro C r q _ hq eq pp ds _ inside _ _ _ law _
  refine law.toWeightedFaces.not_singleton pp ⟨q,hq,eq⟩
    ((encode (Equiv.refl (Fin 6))).symm 1) ?_
  intro s hs
  obtain ⟨d,hd,atFace⟩ := (combine_scope ds s).mp (law.inside s hs)
  have only : d = singleton := List.mem_singleton.mp (inside.subset hd)
  subst d
  rw [contains_only s atFace]

theorem permanent_of_relabel (sub : Subpattern a n A N)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Refuted A N) (B : Interaction) (σ : Equiv.Perm (Fin 6))
    (signs : Realizes a n (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  InitialCertificateRows.transport (k := (a,n)) (σ := σ) signs (cycle_of_template sub cycles)
    (permanent_of_subpattern sub cycles bad _ signs)

/-- The coverage table sends input labels to template labels. Check
both inverse identities, the entire aligned key (zeros included) and
its signed inclusion. Neither permutation nor mask computation is trusted. -/
def assigned (source neg a n A N : Nat) (forward back : Fin 6 → Fin 6) : Bool :=
  ((decide (∀ i, back (forward i) = i) &&
  decide (∀ i, forward (back i) = i)) &&
  decide (∀ i j, pattern a n i j = pattern source neg (back i) (back j))) &&
  fits a n A N

/-- The checked inverse map takes template labels to input labels.
Then σ sends those input labels to species of the given realization. -/
theorem permanent_of_assigned_relabel {source neg a n A N : Nat} {forward back : Fin 6 → Fin 6}
    (ok : assigned source neg a n A N forward back = true)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Refuted A N) (B : Interaction) (σ : Equiv.Perm (Fin 6))
    (signs : Realizes source neg (relabel σ B)) :
    Maths.LotkaVolterra.QualitativelyPermanent B := by
  simp only [assigned,Bool.and_eq_true,decide_eq_true_eq,fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,aligned⟩,sub⟩ := ok
  let q : Equiv.Perm (Fin 6) := ⟨back,forward,right,left⟩
  refine permanent_of_relabel sub cycles bad B (q.trans σ) ?_
  intro i j
  rw [aligned i j]
  exact signs (back i) (back j)

theorem permanent_of_assignment {source neg a n A N : Nat} {forward back : Fin 6 → Fin 6}
    (ok : assigned source neg a n A N forward back = true)
    (cycles : GraphDecision.cycleAccepts (signed A N) = true)
    (bad : Refuted A N) (B : Interaction) (signs : Realizes source neg B) :
    Maths.LotkaVolterra.QualitativelyPermanent B :=
  permanent_of_assigned_relabel ok cycles bad B (Equiv.refl _) signs

end Permanence

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``fits_iff, ``clause_of_subpattern, ``valid_of_facet, ``valid_of_return,
      ``facets, ``returns, ``leaf, ``conjunction, ``refute, ``cycle_of_template,
      ``permanent_of_subpattern, ``permanent_of_relabel,
      ``permanent_of_assigned_relabel, ``permanent_of_assignment] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Optional
