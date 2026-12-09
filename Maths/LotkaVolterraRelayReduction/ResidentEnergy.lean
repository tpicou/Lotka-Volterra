import Maths.LotkaVolterraRelayReduction.CompactLift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Strict dissipation for the recentered seven-species realization on each
resident target face. The bounds use the original three fast equations. -/
namespace Maths.LotkaVolterraRelayReduction.ResidentEnergy
open CompactLift
noncomputable section

def dotF (a b : Fast) := a 0*b 0 + a 1*b 1 + a 2*b 2
def dotW (a b : Slow) := 512*a 0*b 0 + 128*a 1*b 1 + 9*a 2*b 2 + 3072*a 3*b 3
def weights : Slow := ![512,128,9,3072]
def entropy (p x : Slow) := ∑ i, weights i *
  (x i - p i - p i*(Real.log (x i)-Real.log (p i)))
def energy (p x : Slow) (e : Fast) := entropy p x + fastSq e / 2
def energyRate (speed : ℝ) (p x : Slow) (z e : Fast) :=
  dotW (x-p) (fun i => reduced x i+T e i) +
    dotF e (fastField speed z e - dh (slowField x e))

private theorem linear_diff (p x : Slow) (i : Fin 4) :
    reduced x i - reduced p i = linear (x-p) i := by
  fin_cases i <;> simp [reduced,linear] <;> ring

private theorem fast_coupling (e : Fast) :
    |e 1*e 0| + |e 2*e 1| ≤ 3/4 * fastSq e := by
  have h1 := sq_nonneg (4*|e 0|-3*|e 1|)
  have h2 := sq_nonneg (4*|e 2|-3*|e 1|)
  rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h1 h2
  rw [abs_mul, abs_mul]
  dsimp [fastSq]
  nlinarith only [h1,h2,sq_nonneg (e 2),sq_nonneg (e 0)]

private theorem fast_damping (z e : Fast) (speed : ℝ) (hs : 0 ≤ speed)
    (hz : ∀ i, 9*offset/10 ≤ z i ∧ z i ≤ 11*offset/10) :
    dotF e (fastField speed z e) ≤ -(speed*offset/20)*fastSq e := by
  have upper (i : Fin 3) (a : ℝ) : |z i * a| ≤ 11*offset/10 * |a| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ z i from le_trans (by norm_num [offset]) (hz i).1)]
    exact mul_le_mul_of_nonneg_right (hz i).2 (abs_nonneg a)
  have low (i : Fin 3) := mul_le_mul_of_nonneg_right (hz i).1 (sq_nonneg (e i))
  have h1 := (neg_le_abs (z 1*(e 1*e 0))).trans (upper 1 _)
  have h2 := (le_abs_self (z 2*(e 2*e 1))).trans (upper 2 _)
  have c := mul_le_mul_of_nonneg_left (fast_coupling e) (show 0 ≤ 11*offset/10 by norm_num [offset])
  have form : z 0*(e 0)^2 + z 1*(e 1)^2 + z 2*(e 2)^2 +
      z 1*(e 1*e 0) - z 2*(e 2*e 1) ≥ offset/20 * fastSq e := by
    have L0 := low 0
    have L1 := low 1
    have L2 := low 2
    norm_num [offset,fastSq] at h1 h2 L0 L1 L2 c ⊢
    linarith [sq_nonneg (e 0),sq_nonneg (e 1),sq_nonneg (e 2)]
  have mult := mul_le_mul_of_nonneg_left form hs
  dsimp [dotF,fastField]
  linarith only [mult]

private theorem linear_bound (y : Slow) {R : ℝ} (hr : 0 ≤ R) (hy : ∀ i, |y i| ≤ R)
    (i : Fin 4) : |linear y i| ≤ 200000*R := by
  have y0 := abs_le.mp (hy 0)
  have y1 := abs_le.mp (hy 1)
  have y2 := abs_le.mp (hy 2)
  have y3 := abs_le.mp (hy 3)
  fin_cases i <;> apply abs_le.mpr <;> constructor <;> simp [linear] <;> linarith

private theorem t_bound (e : Fast) {V : ℝ} (hv : 0 ≤ V) (he : ∀ j, |e j| ≤ V)
    (i : Fin 4) : |T e i| ≤ 512*V := by
  have e1 := abs_le.mp (he 1)
  have e2 := abs_le.mp (he 2)
  fin_cases i <;> apply abs_le.mpr <;> constructor <;> simp [T] <;> linarith

private theorem dh_bound (v : Slow) {m : ℝ} (hm : 0 ≤ m) (h : ∀ i, |v i| ≤ m)
    (j : Fin 3) : |dh v j| ≤ 300*m := by
  have y0 := abs_le.mp (h 0)
  have y1 := abs_le.mp (h 1)
  have y2 := abs_le.mp (h 2)
  have y3 := abs_le.mp (h 3)
  fin_cases j <;> simp [dh,u] <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem dot_bounds (y : Slow) (e : Fast) {R V : ℝ} (hr : 0 ≤ R) (hv : 0 ≤ V)
    (hy : ∀ i, |y i| ≤ R) (he : ∀ j, |e j| ≤ V) : dotW y (T e) ≤ 1000000*R*V := by
  have coeff (i : Fin 4) (j : Fin 3) : -(R*V) ≤ y i*e j ∧ y i*e j ≤ R*V := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul (hy i) (he j) (abs_nonneg _) hr
  dsimp [dotW,T]
  linarith only [(coeff 0 2).1,(coeff 1 2).2,(coeff 2 2).1,(coeff 3 1).2,mul_nonneg hr hv]

/-- Slow velocity variation with the resident multiplicative prefactors frozen. -/
def frozen (p y : Slow) (e : Fast) : Slow := fun i => p i*(linear y i+T e i)

/-- Quadratic dissipation at arbitrary slow prefactors and fast heights in the
protected box. In particular it certifies the node Jacobian on resident
directions in the coordinates (slow densities, fast tracking errors). -/
theorem frozen_dissipation (speed : ℝ) (p y : Slow) (z e : Fast)
    (hs : 10^26 ≤ speed) (maxX : ∀ i, |p i| ≤ cap)
    (heightsBound : ∀ i, 9*offset/10 ≤ z i ∧ z i ≤ 11*offset/10)
    (hface : y 2 = 0 ∨ y 3 = 0 ∨ (y 0 = 0 ∧ y 1 = 0)) :
    -qform y + dotW y (T e) + dotF e (fastField speed z e-dh (frozen p y e)) ≤
      -(slowSq y+fastSq e)/2 := by
  let R := Real.sqrt (slowSq y)
  let V := Real.sqrt (fastSq e)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have hr2 : R^2 = slowSq y := Real.sq_sqrt (by unfold slowSq; positivity)
  have hv2 : V^2 = fastSq e := Real.sq_sqrt (by unfold fastSq; positivity)
  have hyb (i : Fin 4) : |y i| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs,hr2]
    fin_cases i <;> first | change (y 0)^2 ≤ _ | change (y 1)^2 ≤ _ | change (y 2)^2 ≤ _ | change (y 3)^2 ≤ _
    all_goals dsimp [slowSq]; nlinarith only [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]
  have heb (j : Fin 3) : |e j| ≤ V := by
    apply (sq_le_sq₀ (abs_nonneg _) hv).mp
    rw [sq_abs,hv2]
    fin_cases j <;> first | change (e 0)^2 ≤ _ | change (e 1)^2 ≤ _ | change (e 2)^2 ≤ _
    all_goals dsimp [fastSq]; nlinarith only [sq_nonneg (e 0),sq_nonneg (e 1),sq_nonneg (e 2)]
  have hf (i : Fin 4) : |frozen p y e i| ≤ cap * (200000*R + 512*V) := by
    rw [frozen,abs_mul]
    exact mul_le_mul (maxX i) ((abs_add_le _ _).trans
      (add_le_add (linear_bound y hr hyb i) (t_bound e hv heb i))) (abs_nonneg _)
      (by norm_num [cap])
  have bound (j : Fin 3) : -(e j*dh (frozen p y e) j) ≤ V*(300*(cap*(200000*R+512*V))) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    apply mul_le_mul (heb j) (dh_bound _ (by unfold cap; positivity) hf j) (abs_nonneg _) hv
  have slow := target_dissipation y hface
  have coupling := dot_bounds y e hr hv hyb heb
  have damp := fast_damping z e speed (by linarith) heightsBound
  have ysq := sq_nonneg (R-10^17*V)
  have term : (10^26*(offset/20))*V^2 ≤ (speed*offset/20)*V^2 := by
    exact mul_le_mul_of_nonneg_right (by norm_num [offset] at *; linarith only [hs]) (sq_nonneg V)
  have b0 := bound 0; have b1 := bound 1; have b2 := bound 2
  have drift : dotF e (fastField speed z e - dh (frozen p y e)) =
      dotF e (fastField speed z e) - (e 0*dh (frozen p y e) 0 +
      e 1*dh (frozen p y e) 1 + e 2*dh (frozen p y e) 2) := by dsimp [dotF]; ring
  rw [drift,← hr2,← hv2]
  rw [← hr2] at slow
  rw [← hv2] at damp
  norm_num [cap,offset] at b0 b1 b2 term damp
  nlinarith only [slow,coupling,damp,b0,b1,b2,term,ysq,sq_nonneg V,mul_nonneg hr hv]

/-- Uniform margin on the protected box. The two face equations say each
resident in x or p has zero reduced growth at p. Thus one statement also
covers the relative boundary of each resident face. -/
theorem rate_bound (speed : ℝ) (p x : Slow) (z e : Fast) (hs : 10^26 ≤ speed)
    (hx : ∀ i, 0 ≤ x i) (hm : mass x ≤ cap) (ht : tube e) (hz : z = h x + e)
    (hxp : ∀ i, x i * reduced p i = 0) (hpp : ∀ i, p i * reduced p i = 0)
    (hface : (x-p) 2 = 0 ∨ (x-p) 3 = 0 ∨ ((x-p) 0 = 0 ∧ (x-p) 1 = 0)) :
    energyRate speed p x z e ≤ -(slowSq (x-p) + fastSq e)/2 := by
  let y := x-p
  have hfield (i : Fin 4) : slowField x e i = x i*(linear y i+T e i) := by
    rw [slowField,← linear_diff p x]
    linarith only [hxp i]
  have hf : slowField x e = frozen x y e := funext hfield
  have dot₁ : dotW y (fun i => reduced x i+T e i) = -qform y + dotW y (T e) := by
    have row (i : Fin 4) : y i * reduced x i = y i * linear y i := by
      rw [← linear_diff p x]
      dsimp [y]
      linarith only [hxp i,hpp i]
    dsimp [dotW,qform]
    linarith only [row 0,row 1,row 2,row 3]
  change dotW y _ + _ ≤ -(slowSq y+fastSq e)/2
  rw [dot₁,hf]
  exact frozen_dissipation speed x y z e hs (caps_slow x hx hm)
    (heights x e z (caps_slow x hx hm) ht hz) hface

theorem h_deriv {x : ℝ → Slow} {t : ℝ} {F : Slow}
    (df : ∀ i, HasDerivAt (fun t => x t i) (F i) t) (j : Fin 3) :
    HasDerivAt (fun t => h (x t) j) (dh F j) t := by
  fin_cases j
  · convert! (((df 1).const_mul 32).const_add offset).add ((df 3).const_mul 192) using 1
  · convert! ((((df 0).const_mul 64).const_add offset).sub ((df 1).const_mul 32)).sub
      ((df 3).const_mul 192) using 1
  · convert! (((((df 0).const_mul 64).sub ((df 1).const_mul 32)).add ((df 2).const_mul 6)).sub
      ((df 3).const_mul 192)).const_add offset using 1

/-- Actual time derivative for a resident-face orbit in the original
equations. A zero target abundance contributes its linear term even at a
vanishing coordinate. -/
theorem energy_derivative {x : ℝ → Slow} {z : ℝ → Fast} {speed t : ℝ}
    (p : Slow) (hpos : ∀ i, p i ≠ 0 → x t i ≠ 0)
    (dx : ∀ i, HasDerivAt (fun t => x t i) (slowField (x t) (z t-h (x t)) i) t)
    (dz : ∀ j, HasDerivAt (fun t => z t j) (fastField speed (z t) (z t-h (x t)) j) t) :
    HasDerivAt (fun t => energy p (x t) (z t-h (x t)))
      (energyRate speed p (x t) (z t) (z t-h (x t))) t := by
  let e := fun s => z s-h (x s)
  let E' := fastField speed (z t) (e t) - dh (slowField (x t) (e t))
  have de (j : Fin 3) : HasDerivAt (fun s => e s j) (E' j) t :=
    (dz j).sub (h_deriv dx j)
  have dfast : HasDerivAt (fun u => fastSq (e u) / 2) (dotF (e t) E') t := by
    convert! ((((de 0).pow 2).add ((de 1).pow 2)).add ((de 2).pow 2)).div_const 2 using 1
    simp [dotF]; ring
  have scalar (i : Fin 4) : HasDerivAt
      (fun u => weights i * (x u i - p i - p i*(Real.log (x u i)-Real.log (p i))))
      (weights i * ((x t i-p i) * (reduced (x t) i + T (e t) i))) t := by
    by_cases hzero : p i = 0
    · simpa [hzero,slowField,e] using (dx i).const_mul (weights i)
    · convert! (((dx i).sub_const (p i)).sub ((((dx i).log (hpos i hzero)).sub_const
        (Real.log (p i))).const_mul (p i))).const_mul (weights i) using 1
      dsimp [slowField,e]; field_simp [hpos i hzero]
  have dent := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => scalar i)
  convert! dent.add dfast using 1
  simp [energyRate, dotW, Fin.sum_univ_succ, weights, E', e]; ring

private theorem entropyTerm_nonneg {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hpos : p ≠ 0 → x ≠ 0) : 0 ≤ x - p - p*(Real.log x-Real.log p) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h,hx]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm (hpos h.ne'))
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx' h)) hp
  rw [Real.log_div hx'.ne' h.ne'] at b
  field_simp [h.ne'] at b
  nlinarith only [b]

theorem energy_nonneg (p x : Slow) (e : Fast) (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i)
    (hpos : ∀ i, p i ≠ 0 → x i ≠ 0) : 0 ≤ energy p x e := by
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg _ (entropyTerm_nonneg (hp i) (hx i) (hpos i))
    fin_cases i <;> norm_num [weights]
  · dsimp [fastSq]; positivity


/-- Pointwise hypotheses on a compact subset of the relative interior
of one resident support, in original (slow, fast) coordinates. -/
structure ResidentBox (p : Slow) (a : Slow × Fast) : Prop where
  nonneg : ∀ i, 0 ≤ a.1 i
  active : ∀ i, p i ≠ 0 → a.1 i ≠ 0
  massCap : mass a.1 ≤ cap
  tracking : tube (a.2-h a.1)
  stationary : ∀ i, a.1 i*reduced p i=0
  support : (a.1-p) 2 = 0 ∨ (a.1-p) 3 = 0 ∨ ((a.1-p) 0 = 0 ∧ (a.1-p) 1 = 0)

private def potential (p : Slow) (a : Slow × Fast) := energy p a.1 (a.2-h a.1)

private theorem potential_cont (p : Slow) (a : Slow × Fast)
    (ha : ∀ i, p i ≠ 0 → a.1 i ≠ 0) : ContinuousAt (potential p) a := by
  let U := fun (i : Fin 4) (q : Slow × Fast) => weights i *
    (q.1 i-p i-p i*(Real.log (q.1 i)-Real.log (p i)))
  have hu (i : Fin 4) : ContinuousAt (U i) a := by
    by_cases hp : p i=0
    · simp [U,hp]; fun_prop
    · dsimp [U]; fun_prop (disch := exact ha i hp)
  have hslow : ContinuousAt (fun q : Slow × Fast => entropy p q.1) a := by
    convert ((hu 0).add ((hu 1).add ((hu 2).add (hu 3)))) using 1
    funext q; simp [entropy,U,Fin.sum_univ_succ]
  unfold potential energy
  apply hslow.add
  dsimp [fastSq,h,u]
  fun_prop

/-- A compact invariant subset of a protected resident interior consists
entirely of the lifted target. Local two-sided solution curves through its
points suffice, in particular complete trajectories in an omega limit set. -/
theorem compact_resident_eq {K : Set (Slow × Fast)} (hK : IsCompact K)
    (p : Slow) (hp : ∀ i, 0 ≤ p i) (hpp : ∀ i, p i*reduced p i=0)
    (speed : ℝ) (hs : 10^26 ≤ speed) (region : ∀ a ∈ K, ResidentBox p a)
    (invariant : ∀ a ∈ K, ∃ (x : ℝ → Slow) (z : ℝ → Fast),
      (x 0,z 0) = a ∧ (∀ᶠ t in nhds (0:ℝ), (x t,z t) ∈ K) ∧
      (∀ i, HasDerivAt (fun t => x t i) (slowField (x 0) (z 0-h (x 0)) i) 0) ∧
      (∀ j, HasDerivAt (fun t => z t j) (fastField speed (z 0) (z 0-h (x 0)) j) 0)) :
    ∀ a ∈ K, a = (p,h p) := by
  have atMax (a : Slow × Fast) (ha : a ∈ K) (hmax : IsMaxOn (potential p) K a) :
      a = (p, h p) := by
    obtain ⟨x,z,rfl,ht,dx,dz⟩ := invariant a ha
    have hb := region _ ha
    have hloc : IsLocalMax (fun t => potential p (x t,z t)) 0 :=
      ht.mono (fun t hk => isMaxOn_iff.mp hmax _ hk)
    have he := hloc.hasDerivAt_eq_zero (energy_derivative p hb.active dx dz)
    have hz : z 0 = h (x 0) + (z 0-h (x 0)) := by abel
    have hbound := rate_bound speed p (x 0) (z 0) (z 0-h (x 0)) hs hb.nonneg hb.massCap
      hb.tracking hz hb.stationary hpp hb.support
    rw [he] at hbound
    let y := x 0-p
    let e := z 0-h (x 0)
    have hzsq : slowSq y + fastSq e ≤ 0 := by dsimp [y,e]; linarith only [hbound]
    have xy : ∀ i, y i=0 := by
      intro i; fin_cases i <;> first | change y 0=0 | change y 1=0 | change y 2=0 | change y 3=0
      all_goals dsimp [fastSq,slowSq] at hzsq
      all_goals nlinarith only [hzsq,sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2),
        sq_nonneg (y 3),sq_nonneg (e 0),sq_nonneg (e 1),sq_nonneg (e 2)]
    have ze : ∀ j, e j=0 := by
      intro j; fin_cases j <;> first | change e 0=0 | change e 1=0 | change e 2=0
      all_goals dsimp [fastSq,slowSq] at hzsq
      all_goals nlinarith only [hzsq,sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2),
        sq_nonneg (y 3),sq_nonneg (e 0),sq_nonneg (e 1),sq_nonneg (e 2)]
    have hxeq : x 0=p := funext fun i => sub_eq_zero.mp (xy i)
    have hzeq : z 0=h (x 0) := funext fun j => sub_eq_zero.mp (ze j)
    rw [hzeq,hxeq]
  intro a ha
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn ⟨a,ha⟩
    (fun b hb => (potential_cont p b (region b hb).active).continuousWithinAt)
  have zero : potential p b=0 := by
    rw [atMax b hb hmax]
    simp [potential,energy,entropy,fastSq]
  have allZero (q : Slow × Fast) (hq : q ∈ K) : potential p q=0 := by
    apply le_antisymm
    · exact zero ▸ isMaxOn_iff.mp hmax q hq
    · exact energy_nonneg _ _ _ hp (region q hq).nonneg (region q hq).active
  exact atMax a ha (isMaxOn_iff.mpr (fun q hq => by rw [allZero q hq,allZero a ha]))

end
end Maths.LotkaVolterraRelayReduction.ResidentEnergy
