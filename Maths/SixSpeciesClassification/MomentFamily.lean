import Maths.SixSpeciesClassification.MomentPruning

/-! Observable signs on the exact positive support of a weighted law.
The tilt equations use only those supports where the tilting population
is resident. No lower bound on an individual positive mass is assumed. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
open Maths.Counterexample ResidentCovariance
open ProfileAUVWMixtures (Mask resident)

structure Family where
  faces : List Mask
  high : Nat
  low : Nat
  zero : Mask
  deriving DecidableEq

def Family.covers (f : Family) : Bool :=
  (List.finRange 6).all fun i => f.faces.any fun s => resident s i

def marked (code : Nat) (s : Mask) (i : Fin 6) : Bool := code.testBit (64*i.val+s.val)

/-- Facts used at the start of a derivation. The flag on a literal
selects the sign orientation. The second flag selects strictness. -/
def initial (f : Family) (l : Lit) (strict : Bool) : Bool :=
  match l with
  | (.inr k,.inl i,n) => !n && !strict && k == i
  | (.inr _,.inr _,_) => false
  | (.inl s,.inl i,n) => n && f.faces.contains s && !resident s i
  | (.inl s,.inr i,n) =>
    f.faces.contains s && if n then
      !strict && resident f.zero i && (resident s i || marked f.low s i)
    else (!strict && resident s i) || marked f.high s i

def tilt (f : Family) (k : Fin 6) (j : Index) : List Lit :=
  literal (.inr k) j true ::
    (f.faces.filter (fun s => resident s k)).map fun s => literal (.inl s) j false

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r : State} (w : WeightedFaces σ B r)
    {f : Family}

structure Fits (f : Family) : Prop where
  exact_mass : ∀ s, s ∈ f.faces ↔ 0 < w.w s
  positive : ∀ s ∈ f.faces, ∀ i, marked f.high s i = true → 0 < rate σ B r i s
  nonpositive : ∀ s ∈ f.faces, ∀ i, marked f.low s i = true → rate σ B r i s ≤ 0
  zeros : ∀ i, resident f.zero i = true → mixtureRate σ B r w.w i = 0

def TrueSign (l : Lit) (strict : Bool) : Prop :=
  if strict then 0 < val w l else 0 ≤ val w l

private theorem true_of_pos (l : Lit) (h : 0 < val w l) (s : Bool) : TrueSign w l s := by
  cases s
  · exact h.le
  · exact h

theorem initial_sound (fit : Fits w f) (cov : f.covers = true)
    (l : Lit) (strict : Bool) (h : initial f l strict = true) : TrueSign w l strict := by
  rcases l with ⟨s | k,i | i,n⟩
  · simp only [initial,Bool.and_eq_true_iff,List.contains_iff_mem,Bool.not_eq_true'] at h
    obtain ⟨⟨hn,hs⟩,abs⟩ := h
    subst n
    obtain ⟨t,ht,present⟩ := List.any_eq_true.mp (List.all_eq_true.mp cov i (List.mem_finRange _))
    apply true_of_pos
    change 0 < -center w (pop σ B r i) s
    rw [center,absent s i abs,zero_sub,neg_neg]
    exact mean_pop_pos w i ⟨t,(fit.exact_mass t).mp ht,present⟩
  · obtain ⟨mem,h⟩ := Bool.and_eq_true_iff.mp h
    have hs := List.contains_iff_mem.mp mem
    have hp := (fit.exact_mass s).mp hs
    have res (hr : resident s i = true) : rate σ B r i s = 0 := w.resident_zero s hp i hr
    cases n
    · simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true,Bool.and_eq_true_iff,
        Bool.not_eq_true'] at h
      rcases h with ⟨rfl,hr⟩ | high
      · change 0 ≤ rate σ B r i s - mixtureRate σ B r w.w i
        exact sub_nonneg.mpr ((w.saturated i).trans_eq (res hr).symm)
      · apply true_of_pos
        change 0 < rate σ B r i s - mixtureRate σ B r w.w i
        exact sub_pos.mpr ((w.saturated i).trans_lt (fit.positive s hs i high))
    · simp only [ite_true,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.or_eq_true] at h
      obtain ⟨⟨rfl,z⟩,low⟩ := h
      change 0 ≤ -(rate σ B r i s - mixtureRate σ B r w.w i)
      rw [fit.zeros i z,sub_zero,neg_nonneg]
      exact low.elim (fun hr => (res hr).le) (fit.nonpositive s hs i)
  · simp only [initial,Bool.and_eq_true_iff,Bool.not_eq_true',beq_iff_eq] at h
    obtain ⟨⟨hn,hq⟩,eq⟩ := h
    subst n strict i
    exact (variance w (pop σ B r k)).1
  · cases h

private theorem compensation (v : Mask → ℝ) :
    ((∑ s, v s) < 0 ∨ ∃ s, 0 < v s) ↔ (0 < (∑ s, v s) ∨ ∃ s, v s < 0) := by
  constructor
  · intro p
    by_contra! bad
    rcases p with lt | ⟨s,pos⟩
    · exact lt.not_ge (Finset.sum_nonneg fun t _ => bad.2 t)
    · exact bad.1.not_gt (Finset.sum_pos' (fun t _ => bad.2 t) ⟨s,Finset.mem_univ _,pos⟩)
  · intro p
    by_contra! bad
    rcases p with lt | ⟨s,neg⟩
    · exact lt.not_ge (Finset.sum_nonpos fun t _ => bad.2 t)
    · exact bad.1.not_gt (Finset.sum_neg' (fun t _ => bad.2 t) ⟨s,Finset.mem_univ _,neg⟩)

/-- The covariance of a population with any observable equals a sum
of centered observations with coefficient w(s) times that population. -/
theorem tilt_balanced (fit : Fits w f) (k : Fin 6) (j : Index) :
    Balanced w (tilt f k j) := by
  let t (s : Mask) := w.w s * pop σ B r k s
  let z (s : Mask) := measurement w (.inl s) j
  have eq : measurement w (.inr k) j = ∑ s, t s * z s := by cases j <;> rfl
  have ht (s : Mask) :
      (0 < t s * z s ↔ (s ∈ f.faces ∧ resident s k = true) ∧ 0 < z s) ∧
      (t s * z s < 0 ↔ (s ∈ f.faces ∧ resident s k = true) ∧ z s < 0) := by
    rw [fit.exact_mass]
    rcases (w.nonneg s).eq_or_lt with hz | hs
    · simp [t,← hz]
    cases hr : resident s k with
    | false => simp [t,absent s k hr]
    | true =>
      have pos : 0 < t s := mul_pos hs (w.physical s hs _ ((mem_display σ s k).mpr hr))
      simp [mul_pos_iff_of_pos_left pos,mul_negative pos,hs]
  simp only [Balanced,tilt,List.mem_cons,List.mem_map,List.mem_filter,or_and_right,
    exists_or,exists_eq_left,exists_exists_and_eq_and,val_lit,ite_true,Bool.false_eq_true,
    ite_false,neg_pos,neg_neg_iff_pos,eq]
  simpa only [fun s => (ht s).1,fun s => (ht s).2] using compensation (fun s => t s * z s)

end Maths.SixSpeciesClassification.CondensedReturns.MomentElimination.Pruning
