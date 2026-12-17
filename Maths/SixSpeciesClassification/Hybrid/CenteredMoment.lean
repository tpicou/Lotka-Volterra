import Maths.SixSpeciesClassification.Hybrid.UniformMoment

/-! A centered-observation extension of the finite sign checker. A face law
may omit a species on every occupied face. Then that population is zero
on its entire mass and has centered observation zero there. In addition,
all centered observables have weighted mean zero. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Centered
open Maths.Counterexample ResidentCovariance CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (w : WeightedFaces σ B r)
  {f : Family} {b : LawBatch} {K : Known}

/-- If an observed species is never resident, both weak signs of its centered
population are available. Otherwise strict negativity still needs absence. -/
def seed (f : Family) (l : Lit) (strict : Bool) : Bool :=
  match l with
  | (.inl s,.inl i,n) =>
    f.faces.contains s &&
      if f.faces.any (fun t => resident t i) then n && !resident s i else !strict
  | _ => initial f l strict

theorem mean_zero_of_missing (fit : Fits w f) (i : Fin 6)
    (missing : ∀ t ∈ f.faces, resident t i = false) : mean w (pop σ B r i) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  rcases (w.nonneg s).eq_or_lt with z | hs
  · rw [← z,zero_mul]
  rw [absent s i (missing s ((fit.exact_mass s).mpr hs)),mul_zero]

private theorem of_strict (l : Lit) (h : 0 < val w l) (s : Bool) : TrueSign w l s := by
  cases s
  · exact h.le
  · exact h

theorem seed_sound (fit : Fits w f) (l : Lit) (strict : Bool)
    (h : seed f l strict = true) : TrueSign w l strict := by
  rcases l with ⟨s | k,i | i,n⟩
  · simp only [seed] at h
    obtain ⟨mem,h⟩ := Bool.and_eq_true_iff.mp h
    have hs := List.contains_iff_mem.mp mem
    split at h
    next occurs =>
      obtain ⟨t,ht,present⟩ := List.any_eq_true.mp occurs
      simp only [Bool.and_eq_true_iff,Bool.not_eq_true'] at h
      obtain ⟨rfl,abs⟩ := h
      apply of_strict
      change 0 < -center w (pop σ B r i) s
      rw [center,absent s i abs,zero_sub,neg_neg]
      exact mean_pop_pos w i ⟨t,(fit.exact_mass t).mp ht,present⟩
    next missing =>
      have none (t : Mask) (ht : t ∈ f.faces) : resident t i = false := by
        cases r0 : resident t i with
        | false => rfl
        | true => exact (missing (List.any_eq_true.mpr ⟨t,ht,r0⟩)).elim
      have hz := mean_zero_of_missing w fit i none
      simp only [Bool.not_eq_true'] at h
      subst strict
      cases n <;> simp [TrueSign,val,measurement,center,absent s i (none s hs),hz]
  · simp only [seed] at h
    obtain ⟨mem,h⟩ := Bool.and_eq_true_iff.mp h
    have hs := List.contains_iff_mem.mp mem
    have hp := (fit.exact_mass s).mp hs
    have res (hr : resident s i = true) : rate σ B r i s = 0 := w.resident_zero s hp i hr
    cases n
    · simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true,Bool.and_eq_true_iff,
        Bool.not_eq_true'] at h
      rcases h with ⟨rfl,hr⟩ | high
      · change 0 ≤ rate σ B r i s - mixtureRate σ B r w.w i
        exact sub_nonneg.mpr ((w.saturated i).trans_eq (res hr).symm)
      · apply of_strict
        change 0 < rate σ B r i s - mixtureRate σ B r w.w i
        exact sub_pos.mpr ((w.saturated i).trans_lt (fit.positive s hs i high))
    · simp only [ite_true,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.or_eq_true] at h
      obtain ⟨⟨rfl,z⟩,low⟩ := h
      change 0 ≤ -(rate σ B r i s - mixtureRate σ B r w.w i)
      rw [fit.zeros i z,sub_zero,neg_nonneg]
      exact low.elim (fun hr => (res hr).le) (fit.nonpositive s hs i)
  · simp only [seed,initial,Bool.and_eq_true_iff,Bool.not_eq_true',beq_iff_eq] at h
    obtain ⟨⟨hn,hq⟩,eq⟩ := h
    subst n strict i
    exact (variance w (pop σ B r k)).1
  · cases h


def observations (f : Family) (i : Index) : List Lit :=
  f.faces.map fun s => literal (.inl s) i false

theorem observations_balanced (fit : Fits w f) (i : Index) :
    Balanced w (observations f i) := by
  let z (s : Mask) := measurement w (.inl s) i
  have total : ∑ s, w.w s * z s = 0 := by
    cases i with
    | inl j => exact mean_center w (pop σ B r j)
    | inr j => exact mean_center w (rate σ B r j)
  have ht (s : Mask) :
      (0 < w.w s * z s ↔ s ∈ f.faces ∧ 0 < z s) ∧
      (w.w s * z s < 0 ↔ s ∈ f.faces ∧ z s < 0) := by
    rw [fit.exact_mass]
    rcases (w.nonneg s).eq_or_lt with hz | hs
    · simp [← hz]
    · simp [mul_pos_iff_of_pos_left hs,mul_negative hs,hs]
  have bal : (∃ s, 0 < w.w s * z s) ↔ ∃ s, w.w s * z s < 0 := by
    constructor
    · rintro ⟨s,pos⟩
      by_contra! nonneg
      exact (Finset.sum_pos' (fun t _ => nonneg t) ⟨s,Finset.mem_univ _,pos⟩).ne' total
    · rintro ⟨s,neg⟩
      by_contra! nonpos
      exact (Finset.sum_neg' (fun t _ => nonpos t) ⟨s,Finset.mem_univ _,neg⟩).ne total
  simp only [Balanced,observations,List.mem_map,exists_exists_and_eq_and,val_lit,
    Bool.false_eq_true,ite_false]
  simpa only [fun s => (ht s).1,fun s => (ht s).2] using bal

def seen (f : Family) (K : Known) (l : Lit) (s : Bool) : Bool :=
  seed f l s || K.any fun h => decide (h.1 = l) && (!s || h.2)

/-- Existing equations keep their instruction indices. Codes from row 76
on select the centered population or growth of one species. -/
def centeredLine (b : LawBatch) (f : Family) (c : Nat) : List Lit :=
  let row := c / 32 / 16
  if row < 76 then line b f c
  else
    let j := row - 76
    let idx : Index := if j < 6 then .inl (Fin.ofNat 6 j) else .inr (Fin.ofNat 6 (j-6))
    let xs := observations f idx
    if c.testBit 4 then xs.map reverse else xs

def runCenter (b : LawBatch) (f : Family) (K : Known) : List Nat → Bool
  | [] => false
  | c :: cs =>
    let L := centeredLine b f c
    let strict := L.any fun t => seen f K t true
    if c % 16 == 15 then strict && L.all (fun t => seen f K t false)
    else
      match L[c%16]? with
      | none => false
      | some p =>
        L.all (fun t => decide (t = p) || seen f K t false) &&
          runCenter b f ((reverse p,strict) :: K) cs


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

private theorem center_read (fit : Fits w f) (ok : Valid w K)
    (l : Lit) (s : Bool) (h : seen f K l s = true) : TrueSign w l s := by
  rcases Bool.or_eq_true_iff.mp h with base | mem
  · exact seed_sound w fit _ _ base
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

private theorem center_line (fit : Fits w f) (hb : b.valid = true)
    (signed : Realizes b.key.1 b.key.2 (relabel σ B)) (c : Nat) :
    Balanced w (centeredLine b f c) := by
  unfold centeredLine
  dsimp only
  split
  · exact uniform_line w fit hb signed c
  · split
    · exact Balanced.negate w (observations_balanced w fit _)
    · exact observations_balanced w fit _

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

private theorem center_run (fit : Fits w f) (hb : b.valid = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (proof : List Nat) (ok : Valid w K) (pass : runCenter b f K proof = true) : False := by
  induction proof generalizing K with
  | nil => cases pass
  | cons c cs ih =>
    let L := centeredLine b f c
    have bal : Balanced w L := center_line w fit hb signed c
    let strict := L.any fun t => seen f K t true
    have some_pos (h : strict = true) : ∃ t ∈ L, 0 < val w t := by
      obtain ⟨t,ht,p⟩ := List.any_eq_true.mp h
      exact ⟨t,ht,center_read w fit ok t true p⟩
    simp only [runCenter] at pass
    split at pass
    · obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨t,ht,neg⟩ := bal.mp (some_pos h)
      exact neg.not_ge (center_read w fit ok t false (List.all_eq_true.mp all t ht))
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
          exact center_read w fit ok t false
            ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp others t ht)).resolve_left
              (fun he => ne (of_decide_eq_true he)))
        · exact ok l mem

def accepts (b : LawBatch) (cs : Certificates) : Bool :=
  cs.all fun c => runCenter b c.1 [] c.2

theorem valid_refutes (hb : b.valid = true) (proof : List Nat)
    (pass : runCenter b f [] proof = true)
    (signed : Realizes b.key.1 b.key.2 (relabel σ B)) : ¬ Fits w f := by
  intro fit
  exact center_run w fit hb signed proof (by simp [Valid]) pass

variable {cs : Certificates} {d : Record} {e : Entry} {ds : List Record}
open _root_.Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Uniform
  (candidateUnions candidate_mem verifiedAt)

theorem excludes_at {H : Mask} (valid : b.valid = true) (ok : accepts b cs = true)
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
  (b.key == e.key) && b.valid && accepts b cs && (candidateUnions e).all (verifiedAt cs 0)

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
  for decl in #[``mean_zero_of_missing, ``seed_sound, ``observations_balanced,
      ``valid_refutes, ``excludes_at,
      ``direct_exclusion, ``permanent_of_direct] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Centered
