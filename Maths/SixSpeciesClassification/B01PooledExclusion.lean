import Maths.SixSpeciesClassification.B01PooledFacts
import Maths.SixSpeciesClassification.B01PooledAbstract
import Maths.SixSpeciesClassification.B01PooledFace27

/-! Matrix-level pooled-source exclusion for the B01 four-input family.

The endpoint takes actual physical resident equilibria of the matrix with the optional
input `x = M[5][4]`, the original weights, and the four strict gains `A5, B0, C3 > 0` and
`D4 > 0` when face 44 is selected. No scalar-gap or extracted-resident-data premise is
present. Complete sign-class coverage and the dynamical bridge are separate. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

theorem weighted_eq {w u v : ℝ} (hw : 0≤w) (h : 0<w → u=v) : w*u=w*v := by
  rcases lt_or_eq_of_le hw with hw | hw
  · rw [h hw]
  · rw [← hw]; ring

theorem cancel_scale {N u v : ℝ} (hN : 0<N) (h : N*u=N*v) : u=v :=
  mul_left_cancel₀ (ne_of_gt hN) h

theorem growthX_eq_res1 {z : Parameters} {x : ℝ} {mask : ℕ} {s : State} (hc : z.c ≠ 0)
    (hs : FacePhysicalX z x mask s) (h1 : Present mask 1) :
    growthX z x s = growth (shiftP z (x/z.c)) s := by
  have hr1 : growth z s 1=0 := by
    rw [← growthX_ne5 z x s (by decide)]; exact hs.resident 1 h1
  exact growthX_shift_of_res1 z x s hc hr1

theorem growthX_eq_absent {z : Parameters} {x : ℝ} {mask : ℕ} {s : State}
    (hs : FacePhysicalX z x mask s) (h1 : ¬Present mask 1) (h4 : ¬Present mask 4) :
    growthX z x s = growth (shiftP z x) s :=
  growthX_shift_of_absent z x s (hs.absent 1 h1) (hs.absent 4 h4)

/-! ## Exact identities for the transported faces -/

theorem kB0_identity (z : Parameters) (x : ℝ) :
    z.k*z.B0n-(z.B5n-x*(z.B4n-z.R)) =
    z.R*(shiftP z x).C5n+(z.k*z.t+z.l)*z.B3n+(z.k*z.n+x)*z.B4n := by
  dsimp [shiftP,a0,K,P,L,R,T,B3n,B4n,B0n,B5n,C5n]; ring

theorem B5n_shift (z : Parameters) (x : ℝ) :
    (shiftP z x).B5n = (z.B5n-x*(z.B4n-z.R))+x*z.B4n := by
  dsimp [shiftP,K,L,R,B3n,B4n,B5n]; ring

/-! ## Transported faces -/

section faces
variable {z : Parameters} (hz : Base z) {x : ℝ} (hx : 0≤x)
include hz hx

omit hx in
theorem faceA {A : State} (hA : FacePhysicalX z x 26 A) :
    z.Q*growthX z x A 0 = z.A0n ∧ z.Q*growthX z x A 2 = -z.A2n ∧
    z.Q*growthX z x A 5 = (shiftP z (x/z.c)).A5n := by
  have hc0 : z.c ≠ 0 := ne_of_gt hz.c
  have pA : FacePhysical (shiftP z (x/z.c)) 26 A := physical_shift_of_res1 hc0 hA (by decide)
  rw [growthX_eq_res1 hc0 hA (by decide)]
  refine ⟨?_,?_,?_⟩
  · have := growth26_0 pA; simpa only [shiftP_Q,shiftP_A0n] using this
  · have := growth26_2 pA; simpa only [shiftP_Q,shiftP_A2n] using this
  · have := growth26_5 pA; simpa only [shiftP_Q] using this

omit hx in
theorem faceA' {A A' : State} (hA : FacePhysicalX z x 26 A) (hA' : FacePhysicalX z x 27 A') :
    growthX z x A' 2 = growthX z x A 2 ∧
    growthX z x A' 5 = growthX z x A 5+z.k*growthX z x A 0 := by
  have hc0 : z.c ≠ 0 := ne_of_gt hz.c
  obtain ⟨A0e,A2e,A5e⟩ := faceA hz hA
  have p' : FacePhysical (shiftP z (x/z.c)) 27 A' := physical_shift_of_res1 hc0 hA' (by decide)
  have e' := growthX_eq_res1 hc0 hA' (by decide)
  have h2 := growth27_2 p'
  have h5 := growth27_5 p'
  simp only [shiftP_Q,shiftP_A0n,shiftP_A2n,shiftP_k] at h2 h5
  rw [← e'] at h2 h5
  constructor
  · apply cancel_scale hz.Q_pos; rw [h2, A2e]
  · apply cancel_scale hz.Q_pos; rw [h5, mul_add, A5e, ← A0e]; ring

omit hx in
theorem faceB {B : State} (hB : FacePhysicalX z x 28 B) :
    z.R*growthX z x B 0 = z.B0n ∧ z.R*growthX z x B 5 = -(z.B5n-x*(z.B4n-z.R)) ∧
    0<z.B3n ∧ 0<z.B4n := by
  have pB : FacePhysical z 28 B := physical28_base hB
  refine ⟨?_,?_,?_,?_⟩
  · rw [growthX_ne5 z x B (by decide)]; exact growth28_0 pB
  · rw [growthX_5, mul_add, growth28_5 pB]
    have h4 := coordinate28_4 pB
    linear_combination x*h4
  · rw [← coordinate28_3 pB]; exact mul_pos hz.R_pos (pB.positive 3 (by decide))
  · rw [← coordinate28_4 pB]; exact mul_pos hz.R_pos (pB.positive 4 (by decide))

theorem faceC {C : State} (hC : FacePhysicalX z x 37 C) :
    z.P*growthX z x C 3 = (shiftP z x).C3n ∧ z.P*growthX z x C 4 = -(shiftP z x).C4n ∧
    0<(shiftP z x).C2n ∧ 0<(shiftP z x).C5n := by
  have pC : FacePhysical (shiftP z x) 37 C := physical_shift_of_absent hC (by decide) (by decide)
  rw [growthX_eq_absent hC (by decide) (by decide)]
  refine ⟨?_,?_,?_,?_⟩
  · have := growth37_3 pC; simpa only [shiftP_P] using this
  · have := growth37_4 pC; simpa only [shiftP_P] using this
  · rw [← coordinate37_2 pC]; exact mul_pos (hz.shift hx).P_pos (pC.positive 2 (by decide))
  · rw [← coordinate37_5 pC]; exact mul_pos (hz.shift hx).P_pos (pC.positive 5 (by decide))

theorem faceD {D : State} (hD : FacePhysicalX z x 44 D) :
    z.VD*growthX z x D 0 = -(shiftP z x).D0n ∧ z.VD*growthX z x D 4 = (shiftP z x).D4n ∧
    0<(shiftP z x).D2n := by
  have pD : FacePhysical (shiftP z x) 44 D := physical_shift_of_absent hD (by decide) (by decide)
  rw [growthX_eq_absent hD (by decide) (by decide)]
  refine ⟨?_,?_,?_⟩
  · have := growth44_0 pD; simpa only [shiftP_VD] using this
  · have := growth44_4 pD; simpa only [shiftP_VD] using this
  · rw [← coordinate44_2 pD]; exact mul_pos (hz.shift hx).VD_pos (pD.positive 2 (by decide))

omit hx in
theorem faceF {F : State} (hF : FacePhysicalX z x 50 F) :
    z.Q*growthX z x F 0 = (shiftP z (x/z.c)).F0n ∧
    z.Q*growthX z x F 2 = (shiftP z (x/z.c)).F2n ∧
    z.Q*growthX z x F 3 = -(shiftP z (x/z.c)).F3n := by
  have hc0 : z.c ≠ 0 := ne_of_gt hz.c
  have pF : FacePhysical (shiftP z (x/z.c)) 50 F := physical_shift_of_res1 hc0 hF (by decide)
  rw [growthX_eq_res1 hc0 hF (by decide)]
  refine ⟨?_,?_,?_⟩
  · have := growth50_0 pF; simpa only [shiftP_Q] using this
  · have := growth50_2 pF; simpa only [shiftP_Q] using this
  · have := growth50_3 pF; simpa only [shiftP_Q] using this

theorem faceE {E : State} (hE : FacePhysicalX z x 51 E) :
    (z.P*z.Q)*growthX z x E 2 = (shiftP z (x/z.c)).E2n ∧
    (z.P*z.Q)*growthX z x E 3 = -(shiftP z (x/z.c)).E3n ∧
    0<(shiftP z (x/z.c)).F0n := by
  have hc0 : z.c ≠ 0 := ne_of_gt hz.c
  have hzA : Base (shiftP z (x/z.c)) := hz.shift (div_nonneg hx (le_of_lt hz.c))
  have pE : FacePhysical (shiftP z (x/z.c)) 51 E := physical_shift_of_res1 hc0 hE (by decide)
  rw [growthX_eq_res1 hc0 hE (by decide)]
  refine ⟨?_,?_,?_⟩
  · have := growth51_2 pE; simpa only [shiftP_P,shiftP_Q] using this
  · have := growth51_3 pE; simpa only [shiftP_P,shiftP_Q] using this
  · rw [← insertion_zero_n, ← coordinate51_0 pE]
    exact mul_pos (mul_pos hzA.P_pos hzA.Q_pos) (pE.positive 0 (by decide))

/-! ## Normalized facts -/

/-- The terminal ratio `g*F2 - e*F3 = g*E2 - e*E3`. -/
noncomputable def gammaT (z : Parameters) := (z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q)/z.Q

omit hx in
theorem ratioF {F : State} (hF : FacePhysicalX z x 50 F) :
    z.g*growthX z x F 2-z.e*(-growthX z x F 3) = gammaT z := by
  obtain ⟨-,e2,e3⟩ := faceF hz hF
  have hr := source_ratio_F_n (shiftP z (x/z.c))
  simp only [shiftP_Q,shiftP_g,shiftP_e,shiftP_f,shiftP_d,shiftP_c,shiftP_m,shiftP_q] at hr
  rw [gammaT, eq_div_iff (ne_of_gt hz.Q_pos)]
  linear_combination z.g*e2 + z.e*e3 + hr

theorem ratioE {E : State} (hE : FacePhysicalX z x 51 E) :
    z.g*growthX z x E 2-z.e*(-growthX z x E 3) = gammaT z := by
  obtain ⟨e2,e3,-⟩ := faceE hz hx hE
  have hr := source_ratio_E_n (shiftP z (x/z.c))
  simp only [shiftP_P,shiftP_Q,shiftP_g,shiftP_e,shiftP_f,shiftP_d,shiftP_c,shiftP_m,
    shiftP_q] at hr
  rw [gammaT, eq_div_iff (ne_of_gt hz.Q_pos)]
  apply mul_right_cancel₀ (ne_of_gt hz.P_pos)
  linear_combination z.g*e2 + z.e*e3 + hr

theorem q_of_F {F : State} (hF : FacePhysicalX z x 50 F) (h3 : 0 < -growthX z x F 3) :
    0<z.q := by
  obtain ⟨-,-,e3⟩ := faceF hz hF
  have hzA : Base (shiftP z (x/z.c)) := hz.shift (div_nonneg hx (le_of_lt hz.c))
  have : (shiftP z (x/z.c)).F3n = z.Q*(-growthX z x F 3) := by linear_combination e3
  have hpos : 0<(shiftP z (x/z.c)).F3n := by rw [this]; exact mul_pos hz.Q_pos h3
  simpa only [shiftP_q] using hzA.F3n_forces_q hpos

theorem q_of_E {E : State} (hE : FacePhysicalX z x 51 E) (h3 : 0 < -growthX z x E 3) :
    0<z.q := by
  obtain ⟨-,e3,-⟩ := faceE hz hx hE
  have hzA : Base (shiftP z (x/z.c)) := hz.shift (div_nonneg hx (le_of_lt hz.c))
  have : (shiftP z (x/z.c)).E3n = (z.P*z.Q)*(-growthX z x E 3) := by linear_combination e3
  have hpos : 0<(shiftP z (x/z.c)).E3n := by
    rw [this]; exact mul_pos (mul_pos hz.P_pos hz.Q_pos) h3
  simpa only [shiftP_q] using hzA.E3n_forces_q hpos

omit hx in
theorem gammaT_pos (hq : 0<z.q) : 0<gammaT z :=
  div_pos (hz.gamma_pos hq) hz.Q_pos

theorem F0_of_E {F E : State} (hF : FacePhysicalX z x 50 F) (hE : FacePhysicalX z x 51 E) :
    0<growthX z x F 0 := by
  obtain ⟨e0,-,-⟩ := faceF hz hF
  obtain ⟨-,-,f0⟩ := faceE hz hx hE
  have : 0<z.Q*growthX z x F 0 := by rw [e0]; exact f0
  exact pos_of_mul_pos_right this (le_of_lt hz.Q_pos)

omit hx in
theorem source_bounds {A : State} (hA : FacePhysicalX z x 26 A) :
    1+z.b≤growthX z x A 0 ∧ -growthX z x A 2<z.e-1 := by
  obtain ⟨A0e,A2e,-⟩ := faceA hz hA
  have hQ := hz.Q_pos
  have h0 := hz.A0n_lower
  have h2 := hz.A2n_upper
  constructor
  · by_contra hn; push Not at hn
    have := mul_lt_mul_of_pos_left hn hQ
    linarith only [this, h0, A0e]
  · by_contra hn; push Not at hn
    have := mul_le_mul_of_nonneg_left hn (le_of_lt hQ)
    linarith only [this, h2, A2e]

theorem source_change {B C : State} (hB : FacePhysicalX z x 28 B) (hC : FacePhysicalX z x 37 C) :
    -growthX z x B 5<z.k*growthX z x B 0 := by
  obtain ⟨B0e,B5e,B3pos,B4pos⟩ := faceB hz hB
  obtain ⟨-,-,-,C5pos⟩ := faceC hz hx hC
  have hR := hz.R_pos
  have hid := kB0_identity z x
  have h1 := mul_pos hR C5pos
  have h2 : 0<(z.k*z.t+z.l)*z.B3n := by
    have := hz.k; have := hz.t; have := hz.l; positivity
  have h3 : 0≤(z.k*z.n+x)*z.B4n := by
    have := hz.k; have := hz.n; positivity
  have key : z.R*(z.k*growthX z x B 0-(-growthX z x B 5)) =
      z.k*z.B0n-(z.B5n-x*(z.B4n-z.R)) := by
    linear_combination z.k*B0e + B5e
  have hpos : 0<z.R*(z.k*growthX z x B 0-(-growthX z x B 5)) := by
    rw [key, hid]; linarith only [h1, h2, h3]
  have := pos_of_mul_pos_right hpos (le_of_lt hR)
  linarith only [this]

theorem compensated {A F : State} (hA : FacePhysicalX z x 26 A) (hF : FacePhysicalX z x 50 F)
    (hA2 : 0 < -growthX z x A 2) (hF3 : 0 < -growthX z x F 3) :
    (z.e+z.b)*(-growthX z x F 3) <
      z.g*(growthX z x A 0*growthX z x F 2+(-growthX z x A 2)*growthX z x F 0) := by
  obtain ⟨A0e,A2e,-⟩ := faceA hz hA
  obtain ⟨e0,e2,e3⟩ := faceF hz hF
  have hQ := hz.Q_pos
  have hzA : Base (shiftP z (x/z.c)) := hz.shift (div_nonneg hx (le_of_lt hz.c))
  have hA2n : 0<z.A2n := by
    have : z.A2n = z.Q*(-growthX z x A 2) := by linear_combination A2e
    rw [this]; exact mul_pos hQ hA2
  have hF3n : 0<(shiftP z (x/z.c)).F3n := by
    have : (shiftP z (x/z.c)).F3n = z.Q*(-growthX z x F 3) := by linear_combination e3
    rw [this]; exact mul_pos hQ hF3
  have hcs := hzA.compensated_source_F (by simpa only [shiftP_A2n] using hA2n) hF3n
  simp only [shiftP_e,shiftP_b,shiftP_g,shiftP_Q,shiftP_A0n,shiftP_A2n] at hcs
  have key : z.Q^2*(z.g*(growthX z x A 0*growthX z x F 2+(-growthX z x A 2)*growthX z x F 0)-
      (z.e+z.b)*(-growthX z x F 3)) =
      z.g*(z.A0n*(shiftP z (x/z.c)).F2n+z.A2n*(shiftP z (x/z.c)).F0n)-
      (z.e+z.b)*(shiftP z (x/z.c)).F3n*z.Q := by
    rw [← A0e, ← e2, ← e0, ← neg_neg z.A2n, ← A2e, ← neg_neg (shiftP z (x/z.c)).F3n, ← e3]
    ring
  have hpos : 0<z.Q^2*(z.g*(growthX z x A 0*growthX z x F 2+
      (-growthX z x A 2)*growthX z x F 0)-(z.e+z.b)*(-growthX z x F 3)) := by
    rw [key]; linarith only [hcs]
  have := pos_of_mul_pos_right hpos (le_of_lt (pow_pos hQ 2))
  linarith only [this]

/-- The scalar gap at the actual faces C and D (both at `p+x`). -/
theorem scalar_step {B C D : State} (hB : FacePhysicalX z x 28 B)
    (hC : FacePhysicalX z x 37 C) (hD : FacePhysicalX z x 44 D)
    (he1 : 1<z.e) (hq : 0<z.q) (hB5 : 0 < -growthX z x B 5)
    (hC4 : 0 < -growthX z x C 4) (hD0 : 0 < -growthX z x D 0) :
    z.g*(z.e-1)*(-growthX z x C 4)*(-growthX z x D 0) ≤
      (z.e+z.b)*growthX z x C 3*growthX z x D 4 := by
  obtain ⟨-,B5e,-,B4pos⟩ := faceB hz hB
  obtain ⟨C3e,C4e,C2pos,-⟩ := faceC hz hx hC
  obtain ⟨D0e,D4e,D2pos⟩ := faceD hz hx hD
  have hzC : Base (shiftP z x) := hz.shift hx
  have hP := hz.P_pos; have hVD := hz.VD_pos; have hR := hz.R_pos
  have hC4n : 0<(shiftP z x).C4n := by
    have : (shiftP z x).C4n = z.P*(-growthX z x C 4) := by linear_combination C4e
    rw [this]; exact mul_pos hP hC4
  have hD0n : 0<(shiftP z x).D0n := by
    have : (shiftP z x).D0n = z.VD*(-growthX z x D 0) := by linear_combination D0e
    rw [this]; exact mul_pos hVD hD0
  have hD0old := hzC.D0oldn_pos hD0n
  have hB5C : 0<(shiftP z x).B5n := by
    rw [B5n_shift]
    have h1 : z.B5n-x*(z.B4n-z.R) = z.R*(-growthX z x B 5) := by linear_combination B5e
    have h2 := mul_pos hR hB5
    have h3 : 0≤x*z.B4n := mul_nonneg hx (le_of_lt B4pos)
    linarith only [h1, h2, h3]
  have hcone := hzC.formal_cone_pos he1 D2pos hB5C
  have hH := h50formal_nonneg hzC he1 (by simpa only [shiftP_q] using hq) C2pos D2pos hD0old
    hC4n hcone
  have hHa := le_trans hH (hzC.H50_actual_ge he1 hC4n)
  have key : (shiftP z x).H50actual = z.P*z.VD*((z.e+z.b)*growthX z x C 3*growthX z x D 4-
      z.g*(z.e-1)*(-growthX z x C 4)*(-growthX z x D 0)) := by
    dsimp only [H50actual]
    rw [← C3e, ← D4e, ← neg_neg (shiftP z x).C4n, ← C4e, ← neg_neg (shiftP z x).D0n, ← D0e]
    simp only [shiftP_e,shiftP_b,shiftP_g]
    ring
  rw [key] at hHa
  by_contra hn; push Not at hn
  have := mul_neg_of_pos_of_neg (mul_pos hP hVD) (show (z.e+z.b)*growthX z x C 3*growthX z x D 4-
      z.g*(z.e-1)*(-growthX z x C 4)*(-growthX z x D 0)<0 by linarith only [hn])
  linarith only [this, hHa]

end faces

/-! ## The endpoint -/

/-- **Pooled-source exclusion.** Select face 26 (weight `wa ≥ 0`) and face 27 (weight
`wa' ≥ 0`, `wa+wa' > 0`), faces 28 and 37, optionally 44, and a nonempty subset of
{50, 51}, all actual physical equilibria of the matrix with input `x ≥ 0`. Under the gains
`A5, B0, C3 > 0` and `D4 > 0` when 44 is selected, the weighted growth is not
componentwise nonpositive. Face 26 is required for the gain `A5`; when only 27 is
selected it is supplied by `physicalX26_of_27`. -/
theorem pooled_no_saturation (z : Parameters) (hz : Base z) (x : ℝ) (hx : 0≤x)
    (A A' B C D F E : State)
    (hA : FacePhysicalX z x 26 A) (hB : FacePhysicalX z x 28 B)
    (hC : FacePhysicalX z x 37 C)
    (wa wa' wb wc wd wf we : ℝ)
    (hA' : 0<wa' → FacePhysicalX z x 27 A')
    (hD : 0<wd → FacePhysicalX z x 44 D)
    (hF : 0<wf → FacePhysicalX z x 50 F)
    (hE : 0<we → FacePhysicalX z x 51 E)
    (gA5 : 0<growthX z x A 5) (gB0 : 0<growthX z x B 0) (gC3 : 0<growthX z x C 3)
    (gD4 : 0<wd → 0<growthX z x D 4)
    (hwa : 0≤wa) (hwa' : 0≤wa') (hα : 0<wa+wa') (hwb : 0<wb) (hwc : 0<wc)
    (hwd : 0≤wd) (hwf : 0≤wf) (hwe : 0≤we) (hterm : 0<wf+we)
    (hsat : ∀ i : Fin 6, wa*growthX z x A i+wa'*growthX z x A' i+wb*growthX z x B i+
      wc*growthX z x C i+wd*growthX z x D i+wf*growthX z x F i+we*growthX z x E i≤0) :
    False := by
  have hq : ((0<wf ∧ 0 < -growthX z x F 3) ∨ (0<we ∧ 0 < -growthX z x E 3)) → 0<z.q := by
    rintro (⟨h,h3⟩ | ⟨h,h3⟩)
    · exact q_of_F hz hx (hF h) h3
    · exact q_of_E hz hx (hE h) h3
  have src := source_bounds hz hA
  refine pooled_exclusion z.b z.e z.g z.k
    (growthX z x A 0) (-growthX z x A 2) (growthX z x A 5)
    (growthX z x B 0) (-growthX z x B 5)
    (growthX z x C 3) (-growthX z x C 4)
    (-growthX z x D 0) (growthX z x D 4)
    (growthX z x F 0) (growthX z x F 2) (-growthX z x F 3)
    (growthX z x E 2) (-growthX z x E 3) (gammaT z)
    wa wa' wb wc wd wf we
    hz.b hz.e hz.g hz.k src.1 src.2 gA5 gB0 gC3
    (fun _ => source_change hz hx hB hC)
    (fun h => ratioF hz (hF h)) (fun h => ratioE hz hx (hE h))
    (fun ht => gammaT_pos hz (hq ht))
    (fun h hA2 hF3 => compensated hz hx hA (hF h) hA2 hF3)
    (fun he hf => F0_of_E hz hx (hF hf) (hE he))
    gD4
    (fun hd he1 ht hB5 hC4 hD0 => scalar_step hz hx hB hC (hD hd) he1 (hq ht) hB5 hC4 hD0)
    hwa hwa' hα hwb hwc hwd hwf hwe hterm ?_ ?_ ?_ ?_ ?_
  · have h := hsat 0
    rw [hC.resident 0 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (hA' h).resident 0 (by decide)
    have e' := weighted_eq hwe fun h => (hE h).resident 0 (by decide)
    linarith only [h, a', e']
  · have h := hsat 2
    rw [hB.resident 2 (by decide), hC.resident 2 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (faceA' hz hA (hA' h)).1
    have d' := weighted_eq hwd fun h => (hD h).resident 2 (by decide)
    linarith only [h, a', d']
  · have h := hsat 3
    rw [hA.resident 3 (by decide), hB.resident 3 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (hA' h).resident 3 (by decide)
    have d' := weighted_eq hwd fun h => (hD h).resident 3 (by decide)
    linarith only [h, a', d']
  · have h := hsat 4
    rw [hA.resident 4 (by decide), hB.resident 4 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (hA' h).resident 4 (by decide)
    have f' := weighted_eq hwf fun h => (hF h).resident 4 (by decide)
    have e' := weighted_eq hwe fun h => (hE h).resident 4 (by decide)
    linarith only [h, a', f', e']
  · have h := hsat 5
    rw [hC.resident 5 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (faceA' hz hA (hA' h)).2
    have d' := weighted_eq hwd fun h => (hD h).resident 5 (by decide)
    have f' := weighted_eq hwf fun h => (hF h).resident 5 (by decide)
    have e' := weighted_eq hwe fun h => (hE h).resident 5 (by decide)
    linarith only [h, a', d', f', e']

end Maths.SixSpeciesClassification.B01Pooled
