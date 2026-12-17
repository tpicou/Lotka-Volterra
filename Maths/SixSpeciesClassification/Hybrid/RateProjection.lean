import Maths.SixSpeciesClassification.Hybrid.UniformMoment

/-! A one-sided compensation test for a tilt by growth of a species k
with zero mean growth. Keep the population coefficients of a signed law.
Every omitted coefficient times its growth covariance must be nonnegative
in this particular orientation. The implication is used only in one direction.
The ordinary row and pivot proofs are adapted from UniformMoment. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.RateProjection
open Maths.Counterexample ResidentCovariance CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)
open ProfileACanonical (ArcSign RealizesSign)

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (w : WeightedFaces σ B r)
    {f : Family} {b : LawBatch} {K : Known}

/-- The orientation has already been applied to the coefficient a. -/
def faceSafe (f : Family) (s : Mask) (k i : Fin 6) (a : ArcSign) : Bool :=
  ((((a == 0) || resident s k) || resident s i) ||
  ((a == 1) && ((marked f.high s k && marked f.high s i) ||
                 (marked f.low s k && marked f.low s i)))) ||
  ((a == 2) && ((marked f.high s k && marked f.low s i) ||
                 (marked f.low s k && marked f.high s i)))

def safe (f : Family) (k : Fin 6) (a : Row) : Bool :=
  resident f.zero k && (List.finRange 6).all fun i =>
    f.faces.all fun s => faceSafe f s k i (a (.inr i))

theorem faceSafe_sound (fit : Fits w f) (s : Mask) (hs : s ∈ f.faces)
    (k i : Fin 6) {a : ArcSign} {x : ℝ} (sign : RealizesSign a x)
    (good : faceSafe f s k i a = true) :
    0 ≤ x * (rate σ B r k s * rate σ B r i s) := by
  have mass := (fit.exact_mass s).mp hs
  simp only [faceSafe,Bool.or_eq_true,Bool.and_eq_true_iff,beq_iff_eq] at good
  rcases good with (((hz | hk) | hi) | ⟨hp,hh⟩) | ⟨hn,hh⟩
  · simp only [sign.1 hz,zero_mul,le_refl]
  · have h : rate σ B r k s = 0 := w.resident_zero s mass k hk
    simp only [h,zero_mul,mul_zero,le_refl]
  · have h : rate σ B r i s = 0 := w.resident_zero s mass i hi
    simp only [h,mul_zero,le_refl]
  · apply mul_nonneg (sign.2.1 hp).le
    rcases hh with ⟨p,q⟩ | ⟨p,q⟩
    · exact mul_nonneg (fit.positive s hs k p).le (fit.positive s hs i q).le
    · exact mul_nonneg_of_nonpos_of_nonpos (fit.nonpositive s hs k p) (fit.nonpositive s hs i q)
  · apply mul_nonneg_of_nonpos_of_nonpos (sign.2.2 hn).le
    rcases hh with ⟨p,q⟩ | ⟨p,q⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (fit.positive s hs k p).le (fit.nonpositive s hs i q)
    · exact mul_nonpos_of_nonpos_of_nonneg (fit.nonpositive s hs k p) (fit.positive s hs i q).le

/-- The product of the means vanishes even if the second mean is negative. -/
theorem omitted_nonneg (fit : Fits w f) {k : Fin 6} {a : Row} (good : safe f k a = true)
    (i : Fin 6) {x : ℝ} (sign : RealizesSign (a (.inr i)) x) :
    0 ≤ x * cov w (rate σ B r k) (rate σ B r i) := by
  obtain ⟨zero,all⟩ := Bool.and_eq_true_iff.mp good
  have hz : mean w (rate σ B r k) = 0 := fit.zeros k zero
  rw [cov_eq,hz,zero_mul,sub_zero,mean,Finset.mul_sum]
  apply Finset.sum_nonneg
  intro s _
  rw [mul_left_comm]
  rcases (w.nonneg s).eq_or_lt with eq | hs
  · simp only [← eq,zero_mul,le_refl]
  have mem := (fit.exact_mass s).mpr hs
  exact mul_nonneg hs.le (faceSafe_sound w fit s mem k i sign
    (List.all_eq_true.mp (List.all_eq_true.mp all i (List.mem_finRange _)) s mem))

noncomputable def rateTilt (k : Fin 6) : Index → ℝ :=
  Sum.elim (fun j => cov w (rate σ B r k) (pop σ B r j))
    (fun i => cov w (rate σ B r k) (rate σ B r i))

private theorem rate_law (hb : b.valid = true)
    (signed : Realizes b.key.1 b.key.2 (relabel σ B)) (k : Fin 6) (n : Nat) :
    Holds (lawAt b n) (rateTilt w k) := by
  have direct (i : Fin 6) : Holds (original b.signs i) (rateTilt w k) :=
    original_holds (p := b.signs) (B := relabel σ B)
      (u := fun j => cov w (rate σ B r k) (pop σ B r j))
      (v := fun j => cov w (rate σ B r k) (rate σ B r j)) signed
      (fun j => cov_rate w (rate σ B r k) j) i
  unfold lawAt
  split
  · exact direct _
  cases eq : b.codes[n-6]? with
  | none => exact direct _
  | some code =>
    have mem : code ∈ b.codes := List.mem_of_getElem? eq
    exact LawBatch.sound (u := fun j => cov w (rate σ B r k) (pop σ B r j))
      (v := fun j => cov w (rate σ B r k) (rate σ B r j))
      hb mem signed (fun i => cov_rate w (rate σ B r k) i)

def Directed (L : List Lit) : Prop :=
  (∃ t ∈ L, 0 < val w t) → ∃ t ∈ L, val w t < 0

def projected (k : Fin 6) (a : Row) : List Lit :=
  ((List.finRange 6).filter fun j => a (.inl j) != 0).map fun j =>
    literal (.inr j) (.inr k) (a (.inl j) == 2)

/-- Project a checked law for (Cov(g_k,x), Cov(g_k,g)) onto the first
six coordinates. The remaining weighted sum is at most zero. -/
theorem projected_sound (fit : Fits w f) {k : Fin 6} {a : Row}
    (good : safe f k a = true) (law : Holds a (rateTilt w k)) :
    Directed w (projected k a) := by
  obtain ⟨x,signs,sum⟩ := law
  let term (j : Fin 6) := x (.inl j) * cov w (rate σ B r k) (pop σ B r j)
  have pair (j : Fin 6) :
      (0 < term j ↔ a (.inl j) ≠ 0 ∧
        0 < val w (literal (.inr j) (.inr k) (a (.inl j) == 2))) ∧
      (term j < 0 ↔ a (.inl j) ≠ 0 ∧
        val w (literal (.inr j) (.inr k) (a (.inl j) == 2)) < 0) := by
    simp only [val_lit,measurement,Sum.elim_inr]
    rw [cov_symm w (pop σ B r j) (rate σ B r k)]
    have h := signs (.inl j)
    unfold term
    generalize a (.inl j) = v at h ⊢
    fin_cases v
    · rw [h.1 rfl]
      norm_num
    · have pos := h.2.1 rfl
      norm_num [mul_pos_iff_of_pos_left pos,mul_negative pos]
    · have neg := h.2.2 rfl
      rw [← neg_mul_neg (x (.inl j)) (cov w (rate σ B r k) (pop σ B r j)),
        mul_pos_iff_of_pos_left (neg_pos.mpr neg),mul_negative (neg_pos.mpr neg)]
      norm_num
  have omitted : 0 ≤ ∑ i, x (.inr i) * cov w (rate σ B r k) (rate σ B r i) :=
    Finset.sum_nonneg fun i _ => omitted_nonneg w fit good i (signs (.inr i))
  rw [Fintype.sum_sum_type] at sum
  change (∑ j, term j) + (∑ i, x (.inr i) * cov w (rate σ B r k) (rate σ B r i)) = 0 at sum
  have totals : (∃ j, 0 < term j) → ∃ j, term j < 0 := by
    rintro ⟨j,pos⟩
    by_contra! nonneg
    have posSum := Finset.sum_pos' (s := Finset.univ) (fun t _ => nonneg t)
      ⟨j,Finset.mem_univ _,pos⟩
    exact (add_pos_of_pos_of_nonneg posSum omitted).ne' sum
  simp only [Directed,projected,List.mem_map,List.mem_filter,List.mem_finRange,true_and,
    bne_iff_ne,exists_exists_and_eq_and]
  simpa only [fun j => (pair j).1,fun j => (pair j).2] using totals

def oriented (a : Row) (rev : Bool) : Row :=
  if rev then fun j => flip (a j) else a

def rateLine (b : LawBatch) (f : Family) (code : Nat) : List Lit :=
  let k := Fin.ofNat 6 (code / 512 - 88)
  let a := oriented (lawAt b (code / 32 % 16)) (code.testBit 4)
  if safe f k a then projected k a else []

theorem rateLine_sound (fit : Fits w f) (hb : b.valid = true)
    (signed : Realizes b.key.1 b.key.2 (relabel σ B)) (code : Nat) :
    Directed w (rateLine b f code) := by
  let k := Fin.ofNat 6 (code / 512 - 88)
  let n := code / 32 % 16
  have law : Holds (oriented (lawAt b n) (code.testBit 4)) (rateTilt w k) := by
    unfold oriented
    split
    · exact (rate_law w hb signed k n).flip_row
    · exact rate_law w hb signed k n
  unfold rateLine
  dsimp only
  split
  next h => exact projected_sound w fit h law
  · simp [Directed]

def instruction (b : LawBatch) (f : Family) (code : Nat) : List Lit :=
  if code / 512 < 88 then line b f code else rateLine b f code

def runRate (b : LawBatch) (f : Family) (K : Known) : List Nat → Bool
  | [] => false
  | c :: cs =>
    let L := instruction b f c
    let strict := L.any fun t => knows f K t true
    if c % 16 == 15 then strict && L.all (fun t => knows f K t false)
    else
      match L[c%16]? with
      | none => false
      | some p =>
        L.all (fun t => decide (t = p) || knows f K t false) &&
          runRate b f ((reverse p,strict) :: K) cs

def accepts (b : LawBatch) (cs : Certificates) : Bool :=
  cs.all fun c => c.1.covers && runRate b c.1 [] c.2

private theorem uniform_law (hb : b.valid = true)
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

theorem directed_line (fit : Fits w f) (hb : b.valid = true)
    (signed : Realizes b.key.1 b.key.2 (relabel σ B)) (code : Nat) :
    Directed w (instruction b f code) := by
  unfold instruction
  split
  · exact (uniform_line w fit hb signed code).mp
  · exact rateLine_sound w fit hb signed code

private theorem uniform_pivot {L : List Lit} (bal : Directed w L) (p : Lit) (hp : p ∈ L)
    (others : ∀ t ∈ L, t ≠ p → 0 ≤ val w t) (strict : Bool)
    (some_pos : strict = true → ∃ t ∈ L, 0 < val w t) :
    TrueSign w (reverse p) strict := by
  have forced (somewhere : ∃ t ∈ L, 0 < val w t) : val w p < 0 := by
    obtain ⟨t,ht,neg⟩ := bal somewhere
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

private theorem rate_run (fit : Fits w f) (covers : f.covers = true) (hb : b.valid = true)
    (signed : CondensedFacetTransport.Realizes b.key.1 b.key.2 (relabel σ B))
    (proof : List Nat) (ok : Valid w K) (pass : runRate b f K proof = true) : False := by
  induction proof generalizing K with
  | nil => cases pass
  | cons c cs ih =>
    let L := instruction b f c
    have bal : Directed w L := directed_line w fit hb signed c
    let strict := L.any fun t => knows f K t true
    have some_pos (h : strict = true) : ∃ t ∈ L, 0 < val w t := by
      obtain ⟨t,ht,p⟩ := List.any_eq_true.mp h
      exact ⟨t,ht,uniform_read w fit covers ok t true p⟩
    simp only [runRate] at pass
    split at pass
    · obtain ⟨h,all⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨t,ht,neg⟩ := bal (some_pos h)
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

theorem valid_refutes (hb : b.valid = true) (proof : List Nat)
    (pass : (f.covers && runRate b f [] proof) = true)
    (signed : Realizes b.key.1 b.key.2 (relabel σ B)) : ¬ Fits w f := by
  intro fit
  obtain ⟨covers,checked⟩ := Bool.and_eq_true_iff.mp pass
  exact rate_run w fit covers hb signed proof (by simp [Valid]) checked

variable {cs : Certificates} {d : Record}
open _root_.Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.Uniform
  (verifiedAt)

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

open Lean Elab Command in
run_cmd do
  for decl in #[``faceSafe_sound, ``omitted_nonneg, ``projected_sound, ``rateLine_sound,
      ``directed_line, ``valid_refutes, ``excludes_at] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning.RateProjection
