import Maths.SixSpeciesClassification.MomentSupport
import Maths.SixSpeciesClassification.MomentDomainBridge

/-! Uniform soundness of the existing sign-trace checker. The only check
on a new law batch is LawBatch.valid. The inductive argument below adapts
MomentPruning and MomentCheck, without changing their instruction semantics.
The final wrappers can also test a shared mask of zero-mean growth rows. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Uniform
open Maths.Counterexample ResidentCovariance CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (w : WeightedFaces σ B r)

private theorem uniform_law {b : LawBatch} (hb : b.valid = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (o : Observation) (n : Nat) : Balanced w (signedRow (lawAt b n) o) := by
  apply signedRow_balanced
  have direct (i : Fin 6) : Holds (original b.signs i) (measurement w o) := by
    cases o with
    | inl s =>
      exact original_holds (p := b.signs) (B := relabel σ B)
        (u := fun j => center w (pop σ B r j) s)
        (v := fun j => center w (rate σ B r j) s) signed (fun i => center_rate w i s) i
    | inr k =>
      exact original_holds (p := b.signs) (B := relabel σ B)
        (u := fun j => cov w (pop σ B r k) (pop σ B r j))
        (v := fun j => cov w (pop σ B r k) (rate σ B r j)) signed
        (fun i => cov_rate w (pop σ B r k) i) i
  unfold lawAt
  split
  · exact direct _
  cases eq : b.codes[n-6]? with
  | none => exact direct _
  | some code =>
    have mem : code ∈ b.codes := List.mem_of_getElem? eq
    cases o with
    | inl s => exact LawBatch.sound hb mem signed (fun i => center_rate w i s)
    | inr k => exact LawBatch.sound hb mem signed (fun i => cov_rate w (pop σ B r k) i)

variable {f : Family} {b : LawBatch} {K : Known}

private theorem uniform_read (fit : Fits w f) (covers : f.covers = true) (ok : Valid w K)
    (l : Lit) (s : Bool) (h : knows f K l s = true) : TrueSign w l s := by
  rcases Bool.or_eq_true_iff.mp h with base | mem
  · exact initial_sound w fit covers _ _ base
  obtain ⟨⟨m,t⟩,hm,found⟩ := List.any_eq_true.mp mem
  have checked := ok _ hm
  change TrueSign w m t at checked
  change (decide (m = l) && (!s || t)) = true at found
  obtain ⟨same,st⟩ := Bool.and_eq_true_iff.mp found
  obtain rfl := of_decide_eq_true same
  cases s <;> cases t <;> first | exact checked | exact le_of_lt checked | contradiction

private theorem uniform_line (fit : Fits w f) (hb : b.valid = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B)) (c : Nat) :
    Balanced w (line b f c) := by
  have all (n : Nat) : Balanced w (terms b f n) := by
    unfold terms
    dsimp only
    split
    · exact uniform_law w hb signed _ _
    · exact tilt_balanced w fit _ _
  unfold line
  dsimp only
  split
  · exact Balanced.negate w (all _)
  · exact all _

private theorem uniform_pivot {L : List Lit} (bal : Balanced w L) (p : Lit) (hp : p ∈ L)
    (others : ∀ t ∈ L, t ≠ p → 0 ≤ val w t) (strict : Bool)
    (some_pos : strict = true → ∃ t ∈ L, 0 < val w t) :
    TrueSign w (reverse p) strict := by
  have forced (somewhere : ∃ t ∈ L, 0 < val w t) : val w p < 0 := by
    obtain ⟨t,ht,neg⟩ := bal.mp somewhere
    by_cases e : t = p
    · exact e ▸ neg
    exact (neg.not_ge (others t ht e)).elim
  unfold TrueSign
  rw [val_reverse]
  cases strict
  · change 0 ≤ -val w p
    rw [neg_nonneg]
    by_contra! pos
    exact pos.not_ge (forced ⟨p,hp,pos⟩).le
  · exact neg_pos.mpr (forced (some_pos rfl))

private theorem uniform_run (fit : Fits w f) (covers : f.covers = true) (hb : b.valid = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (proof : List Nat) (ok : Valid w K) (pass : run b f K proof = true) : False := by
  induction proof generalizing K with
  | nil => cases pass
  | cons c cs ih =>
    let L := line b f c
    have bal : Balanced w L := uniform_line w fit hb signed c
    let strict := L.any fun t => knows f K t true
    have some_pos (h : strict = true) : ∃ t ∈ L, 0 < val w t := by
      obtain ⟨t,ht,p⟩ := List.any_eq_true.mp h
      exact ⟨t,ht,uniform_read w fit covers ok t true p⟩
    simp only [run] at pass
    split at pass
    · obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨t,ht,neg⟩ := bal.mp (some_pos h)
      exact neg.not_ge (uniform_read w fit covers ok t false (List.all_eq_true.mp all t ht))
    · split at pass
      · contradiction
      next p eq =>
        obtain ⟨others,tail⟩ := Bool.and_eq_true_iff.mp pass
        refine ih ?_ tail
        intro l hl
        rcases List.mem_cons.mp hl with same | mem
        · subst l
          refine uniform_pivot w bal p (List.mem_of_getElem? eq) ?_ strict some_pos
          intro t ht ne
          exact uniform_read w fit covers ok t false
            ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp others t ht)).resolve_left
              (fun he => ne (of_decide_eq_true he)))
        · exact ok l mem

/-- An accepted certificate rules out this exact positive-mass family on
the actual faces of every realization satisfying the listed signs. -/
theorem valid_refutes (hb : b.valid = true) (proof : List Nat)
    (pass : refutes b f proof = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B)) :
    ¬ Fits w f := by
  intro fit
  obtain ⟨covers,checked⟩ := Bool.and_eq_true_iff.mp pass
  exact uniform_run w fit covers hb signed proof (by simp [Valid]) checked

variable {cs : Certificates} {d : Record} {e : Entry} {ds : List Record}

/-- Check only implications concerning membership of the 64 supports.
Compatible lists missing an entire implied scope cannot be the true list. -/
def includesImplied (e : Entry) (d : Record) : Bool :=
  e.records.all fun t =>
    if t.high &&& d.high = t.high ∧ t.low &&& d.low = t.low then
      (List.finRange 64).all fun s => decide (t.scope.testBit s.val = true → d.scope.testBit s.val = true)
    else true

theorem includes_implied (closed : ClosedSigns e ds) :
    includesImplied e (CondensedReturns.combine ds) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  split
  next h =>
    have mem := closed t ht h.1 h.2
    apply List.all_eq_true.mpr
    intro s _
    exact decide_eq_true (fun hs => (combine_scope ds s).mpr ⟨t,mem,hs⟩)
  · rfl

def candidateUnions (e : Entry) : List Record :=
  (Support.unions e.records).filter (includesImplied e)

theorem candidate_mem (sub : ds.Sublist e.records)
    (pairs : ∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) (closed : ClosedSigns e ds) :
    CondensedReturns.combine ds ∈ candidateUnions e :=
  List.mem_filter.mpr ⟨Support.mem_unions sub pairs,includes_implied closed⟩

/-- Match the exact positive-mass family. Erase the extra zero mask while
matching, then reinstate it using the law supplied by the dynamics. -/
def verifiedAt (cs : Certificates) (H : Mask) (d : Record) : Bool :=
  (Support.families d).all fun code =>
    cs.any fun c => c.1.zero == H && Support.usable d code { c.1 with zero := 0 }

theorem excludes_at {H : Mask} (valid : b.valid = true) (ok : accepted b cs = true)
    (cover : verifiedAt cs H d = true) (signs : Realizes b.key.1 b.key.2 (relabel σ B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ i, resident H i = true → mixtureRate σ B r v.w i = 0) : False := by
  classical
  let ss := (List.finRange 64).filter fun s => decide (0 < v.w s)
  have mass (s : Mask) : s ∈ ss ↔ 0 < v.w s := by simp [ss]
  have code := Support.mem_families (possible_of_mass v agree mass)
  obtain ⟨c,hc,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ code)
  obtain ⟨eq,used⟩ := Bool.and_eq_true_iff.mp found
  have fit := (Support.usable_sound used).fits v.toWeightedFaces agree mass
  apply valid_refutes v.toWeightedFaces valid c.2 (List.all_eq_true.mp ok _ hc) signs
  refine ⟨fit.exact_mass,fit.positive,fit.nonpositive,?_⟩
  intro i hi
  exact zero i (by rw [← beq_iff_eq.mp eq]; exact hi)

def direct (b : LawBatch) (cs : Certificates) (e : Entry) : Bool :=
  (b.key == e.key) && b.valid && accepted b cs && (candidateUnions e).all (verifiedAt cs 0)

theorem direct_exclusion (proof : direct b cs e = true)
    (signs : Realizes e.key.1 e.key.2 (relabel σ B)) (sub : ds.Sublist e.records)
    (pairs : ∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) (closed : ClosedSigns e ds)
    (agree : (CondensedReturns.combine ds).agrees (positive σ B r)) (v : LocalMixture σ B r (CondensedReturns.combine ds)) :
    False := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq] at proof
  obtain ⟨⟨⟨eq,hb⟩,ok⟩,all⟩ := proof
  exact excludes_at hb ok (List.all_eq_true.mp all _ (candidate_mem sub pairs closed))
    (by rw [eq]; exact signs) agree v (fun i h => by simp [resident] at h)

theorem permanent_of_direct
    (proof : direct b cs e = true)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid e.key.1 e.key.2 v)
    (cycles : GraphDecision.cycleAccepts (signed e.key.1 e.key.2) = true)
    (returns : Refuted e.key.1 e.key.2 e.records)
    (valid : e.valid = true)
    (A : Interaction) (matchesA : Realizes e.key.1 e.key.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  refine qualitative_of_joint_exclusion e facet cycles returns valid ?_ A matchesA
  intro B r q signs _ _ _ ds _ sub pairs closed agree v _
  exact direct_exclusion (σ := Equiv.refl _) proof signs sub pairs closed agree v

open Lean Elab Command in
run_cmd do
  for decl in #[``valid_refutes, ``includes_implied, ``candidate_mem, ``excludes_at,
      ``direct_exclusion, ``permanent_of_direct] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Uniform
