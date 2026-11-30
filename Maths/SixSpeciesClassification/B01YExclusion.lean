import Maths.SixSpeciesClassification.B01YFaces
import Maths.SixSpeciesClassification.B01YScalar

/-! Matrix-level exclusion for the y-classes of the B01 family.

Matrix: the B01 matrix with inputs `x = M[5][4]` and `y = M[1][2]`, `a = m = p = 0`.
Selections: sources 26 and/or 27, faces 28 and 37, optionally 44, and terminals 49 and/or
51 (both E-like: zero growth in row 0). Gains: `A5, B0, C3 > 0`, `D4 > 0` when 44 is
selected, and, only when both terminals are selected, negative row-3 growth at each.

The terminals force `h + q > 0` (not `q > 0`), so the scalar step uses Lemma Y. The two
terminals enter `pooled_exclusion` as one merged E-like terminal. -/
namespace Maths.SixSpeciesClassification.B01Pooled
open BulkDistinct BulkDistinct.Parameters

section ysimp
variable (z : Parameters) (x y : ℝ)
@[simp] theorem zY_b : (zY z x y).b = z.b := rfl
@[simp] theorem zY_c : (zY z x y).c = z.c := rfl
@[simp] theorem zY_d : (zY z x y).d = z.d := rfl
@[simp] theorem zY_e : (zY z x y).e = z.e := rfl
@[simp] theorem zY_f : (zY z x y).f = z.f := rfl
@[simp] theorem zY_g : (zY z x y).g = z.g := rfl
@[simp] theorem zY_k : (zY z x y).k = z.k := rfl
@[simp] theorem zY_m : (zY z x y).m = z.m := rfl
@[simp] theorem zY_P : (zY z x y).P = z.P := rfl
@[simp] theorem zY_Q : (zY z x y).Q = z.Q := rfl
theorem zY_q : (zY z x y).q = z.q+z.h*y := by
  show (z.i+z.h*y)-z.j = z.i-z.j+z.h*y; ring
end ysimp

section scalar
variable {z : Parameters} (hz : Base z) {x : ℝ} (hx : 0≤x)
include hz hx

/-- The scalar step with `h+q > 0` (Lemma Y) in place of `q > 0`. -/
theorem scalar_step_hq {B C D : State} (hB : FacePhysicalX z x 28 B)
    (hC : FacePhysicalX z x 37 C) (hD : FacePhysicalX z x 44 D)
    (he1 : 1<z.e) (hhq : 0<z.h+z.q) (hB5 : 0 < -growthX z x B 5)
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
  have hH := h50formal_nonneg_hq hzC he1 (by simpa only [shiftP_h, shiftP_q] using hhq) C2pos D2pos
    hD0old hC4n hcone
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

end scalar

set_option maxHeartbeats 1000000 in
/-- **y-pooled exclusion.** -/
theorem ypooled_no_saturation (z : Parameters) (hz : Base z) (ha : z.a=0) (hm : z.m=0) (hp : z.p=0)
    (x y : ℝ) (hx : 0≤x) (hy : 0≤y)
    (A A' B C D G E : State)
    (hA : FacePhysicalXY z x y 26 A) (hB : FacePhysicalXY z x y 28 B)
    (hC : FacePhysicalXY z x y 37 C)
    (wa wa' wb wc wd wg we : ℝ)
    (hA' : 0<wa' → FacePhysicalXY z x y 27 A') (hD : 0<wd → FacePhysicalXY z x y 44 D)
    (hG : 0<wg → FacePhysicalXY z x y 49 G) (hE : 0<we → FacePhysicalXY z x y 51 E)
    (gA5 : 0<growthXY z x y A 5) (gB0 : 0<growthXY z x y B 0) (gC3 : 0<growthXY z x y C 3)
    (gD4 : 0<wd → 0<growthXY z x y D 4)
    (gT : 0<wg → 0<we → 0 < -growthXY z x y G 3 ∧ 0 < -growthXY z x y E 3)
    (hwa : 0≤wa) (hwa' : 0≤wa') (hα : 0<wa+wa') (hwb : 0<wb) (hwc : 0<wc)
    (hwd : 0≤wd) (hwg : 0≤wg) (hwe : 0≤we) (hterm : 0<wg+we)
    (hsat : ∀ i : Fin 6, wa*growthXY z x y A i+wa'*growthXY z x y A' i+wb*growthXY z x y B i+
      wc*growthXY z x y C i+wd*growthXY z x y D i+wg*growthXY z x y G i+we*growthXY z x y E i≤0) :
    False := by
  have hc0 : z.c ≠ 0 := ne_of_gt hz.c
  have hzY : Base (zY z x y) := hz.zY hx hy
  have hQ := hz.Q_pos; have hP := hz.P_pos
  have hBx := physicalX_of_no1 hB (by decide)
  have hCx := physicalX_of_no1 hC (by decide)
  -- the source face at zY
  have pA := physical_zY ha hm hp hc0 hy hA (by decide) (by decide)
  have eA := growthXY_eq_zY z ha hm hp hc0 x y A (hA.absent 2 (by decide)) (hA.resident 1 (by decide))
  have A0e : z.Q*growthXY z x y A 0 = (zY z x y).A0n := by
    rw [eA]; have := growth26_0 pA; rwa [zY_Q] at this
  have A2e : z.Q*growthXY z x y A 2 = -(zY z x y).A2n := by
    rw [eA]; have := growth26_2 pA; rwa [zY_Q] at this
  have A5e : z.Q*growthXY z x y A 5 = (zY z x y).A5n := by
    rw [eA]; have := growth26_5 pA; rwa [zY_Q] at this
  have src0 : 1+z.b≤growthXY z x y A 0 := by
    have h0 := hzY.A0n_lower; simp only [zY_b, zY_Q] at h0
    by_contra hn; push Not at hn
    have := mul_lt_mul_of_pos_left hn hQ; linarith
  have src2 : -growthXY z x y A 2<z.e-1 := by
    have h2 := hzY.A2n_upper; simp only [zY_e, zY_Q] at h2
    by_contra hn; push Not at hn
    have := mul_le_mul_of_nonneg_left hn (le_of_lt hQ); linarith
  -- the second source
  have A'2 : wa'*growthXY z x y A' 2 = wa'*growthXY z x y A 2 := by
    refine weighted_eq hwa' fun h => ?_
    have p' := physical_zY ha hm hp hc0 hy (hA' h) (by decide) (by decide)
    have e' := growthXY_eq_zY z ha hm hp hc0 x y A' ((hA' h).absent 2 (by decide))
      ((hA' h).resident 1 (by decide))
    apply cancel_scale hQ
    rw [A2e, e']; have := growth27_2 p'; rwa [zY_Q] at this
  have A'5 : wa'*growthXY z x y A' 5 = wa'*(growthXY z x y A 5+z.k*growthXY z x y A 0) := by
    refine weighted_eq hwa' fun h => ?_
    have p' := physical_zY ha hm hp hc0 hy (hA' h) (by decide) (by decide)
    have e' := growthXY_eq_zY z ha hm hp hc0 x y A' ((hA' h).absent 2 (by decide))
      ((hA' h).resident 1 (by decide))
    have h5 := growth27_5 p'
    simp only [zY_Q, zY_k] at h5
    rw [← e'] at h5
    apply cancel_scale hQ
    rw [h5, mul_add, A5e, ← A0e]; ring
  -- terminal 49
  have Gfacts : 0<wg → (z.g*growthXY z x y G 2-z.e*(-growthXY z x y G 3) =
      z.g+z.g*z.d*(z.h+z.q)+z.e*(1+z.f)) ∧ (0 < -growthXY z x y G 3 → 0<z.h+z.q) := by
    intro h
    have hGx := physicalX_of_no1 (hG h) (by decide)
    have G2 := growth49_2 hGx; have G3 := growth49_3 hGx; have G5 := coordinate49_5 hGx
    rw [growthXY_ne1 z x y G (by decide), growthXY_ne1 z x y G (by decide)]
    refine ⟨?_, fun h3 => ?_⟩
    · rw [G2, G3, hm]; dsimp [q]; ring
    · rw [G3] at h3
      have hs5 : 0<G 5-1 := by
        have := hz.g; have := hz.f
        by_contra hn; push Not at hn
        have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hz.g) hn; linarith
      rw [ha, hp] at G5
      have hpos : 0<(z.k*z.n+x)*(z.h+z.i-z.j) := by
        have := mul_pos hP hs5; have := hz.k; have := hz.t; have := hz.l
        have : 0≤z.k*(0+z.t) := by positivity
        linarith
      have hkn : 0≤z.k*z.n+x := by have := hz.k; have := hz.n; positivity
      have : 0<z.h+z.i-z.j := by
        by_contra hn; push Not at hn
        have := mul_nonpos_of_nonneg_of_nonpos hkn hn; linarith
      show 0<z.h+(z.i-z.j); linarith
  -- terminal 51
  have Efacts : 0<we → 0 < -growthXY z x y E 3 →
      0<z.g*growthXY z x y E 2-z.e*(-growthXY z x y E 3) ∧ 0<z.h+z.q := by
    intro h h3
    have pE := physical_zY ha hm hp hc0 hy (hE h) (by decide) (by decide)
    have eE := growthXY_eq_zY z ha hm hp hc0 x y E ((hE h).absent 2 (by decide))
      ((hE h).resident 1 (by decide))
    have E2e : (z.P*z.Q)*growthXY z x y E 2 = (zY z x y).E2n := by
      rw [eE]; have := growth51_2 pE; rwa [zY_P, zY_Q] at this
    have E3e : (z.P*z.Q)*growthXY z x y E 3 = -(zY z x y).E3n := by
      rw [eE]; have := growth51_3 pE; rwa [zY_P, zY_Q] at this
    have E1e : (z.P*z.Q)*(E 1+y) = (zY z x y).E1n := by
      have := coordinate51_1 pE; rw [zY_P, zY_Q] at this; simpa only [raise1, Function.update_self] using this
    have hPQ := mul_pos hP hQ
    have hE3n : 0<(zY z x y).E3n := by
      have : (zY z x y).E3n = (z.P*z.Q)*(-growthXY z x y E 3) := by linear_combination E3e
      rw [this]; exact mul_pos hPQ h3
    have hqY := hzY.E3n_forces_q hE3n
    have hr := source_ratio_E_n (zY z x y)
    simp only [zY_P, zY_Q, zY_g, zY_e, zY_f, zY_d, zY_c, zY_m] at hr
    have hgam := hzY.gamma_pos hqY
    simp only [zY_Q, zY_g, zY_e, zY_f, zY_d, zY_c, zY_m] at hgam
    constructor
    · have hid : (z.P*z.Q)*(z.g*growthXY z x y E 2-z.e*(-growthXY z x y E 3)) =
          z.P*(z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*(zY z x y).q) := by
        linear_combination z.g*E2e+z.e*E3e+hr
      have : 0<(z.P*z.Q)*(z.g*growthXY z x y E 2-z.e*(-growthXY z x y E 3)) := by
        rw [hid]; exact mul_pos hP hgam
      exact (mul_pos_iff_of_pos_left hPQ).mp this
    · -- E physical: E 1 > 0, i.e. y < 1 + c(h+q)
      have hE1 := (hE h).positive 1 (by decide)
      have hE1n : (zY z x y).E1n = z.P*(z.Q+z.c*(zY z x y).q) := rfl
      rw [hE1n, zY_q] at E1e
      have hlt : z.Q*y<z.Q+z.c*(z.q+z.h*y) := by
        have := mul_pos hPQ hE1
        have hPpos := hP
        have : z.P*(z.Q*y) < z.P*(z.Q+z.c*(z.q+z.h*y)) := by nlinarith
        exact lt_of_mul_lt_mul_left this (le_of_lt hP)
      rw [zY_q] at hqY
      have hQd : z.Q = 1+z.c*z.h := rfl
      rw [hQd] at hlt
      have hy1 : y<1+z.c*(z.h+z.q) := by nlinarith
      by_contra hn; push Not at hn
      have hc := hz.c; have hh := hz.h
      have : y<1 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hn]
      have : z.h*y<z.h := by nlinarith
      linarith
  -- terminal case analysis
  have hterms : 0 < wg*(-growthXY z x y G 3)+we*(-growthXY z x y E 3) →
      0<z.h+z.q ∧ 0<wg*(z.g*growthXY z x y G 2-z.e*(-growthXY z x y G 3))+
        we*(z.g*growthXY z x y E 2-z.e*(-growthXY z x y E 3)) := by
    intro h3
    have hgpos : ∀ hg : 0<wg, 0<z.h+z.q → 0<z.g*growthXY z x y G 2-z.e*(-growthXY z x y G 3) := by
      intro hg hhq; rw [(Gfacts hg).1]
      have := hz.g; have := hz.d; have := hz.e; have := hz.f; positivity
    rcases lt_or_eq_of_le hwg with hg | hg <;> rcases lt_or_eq_of_le hwe with he' | he'
    · obtain ⟨tG, tE⟩ := gT hg he'
      have hhq := (Gfacts hg).2 tG
      obtain ⟨hEg, -⟩ := Efacts he' tE
      exact ⟨hhq, by have := mul_pos hg (hgpos hg hhq); have := mul_pos he' hEg; linarith⟩
    · rw [← he'] at h3 ⊢; simp only [zero_mul, add_zero] at h3 ⊢
      have tG : 0 < -growthXY z x y G 3 := (mul_pos_iff_of_pos_left hg).mp h3
      have hhq := (Gfacts hg).2 tG
      exact ⟨hhq, mul_pos hg (hgpos hg hhq)⟩
    · rw [← hg] at h3 ⊢; simp only [zero_mul, zero_add] at h3 ⊢
      have tE : 0 < -growthXY z x y E 3 := (mul_pos_iff_of_pos_left he').mp h3
      obtain ⟨hEg, hhq⟩ := Efacts he' tE
      exact ⟨hhq, mul_pos he' hEg⟩
    · rw [← hg, ← he'] at hterm; simp at hterm
  -- the merged terminal
  set W := wg+we with hW
  set E2' := (wg*growthXY z x y G 2+we*growthXY z x y E 2)/W with hE2'
  set E3' := (wg*(-growthXY z x y G 3)+we*(-growthXY z x y E 3))/W with hE3'
  set Γ' := (wg*(z.g*growthXY z x y G 2-z.e*(-growthXY z x y G 3))+
      we*(z.g*growthXY z x y E 2-z.e*(-growthXY z x y E 3)))/W with hΓ'
  have hE3pos : 0<E3' → 0<wg*(-growthXY z x y G 3)+we*(-growthXY z x y E 3) := by
    intro h; rw [hE3'] at h; exact (div_pos_iff_of_pos_right hterm).mp h
  have hWE2 : W*E2' = wg*growthXY z x y G 2+we*growthXY z x y E 2 := by
    rw [hE2']; field_simp
  have hWE3 : W*E3' = wg*(-growthXY z x y G 3)+we*(-growthXY z x y E 3) := by
    rw [hE3']; field_simp
  have hzero : ∀ u : ℝ, (0:ℝ)*u = 0 := fun u => zero_mul u
  refine pooled_exclusion z.b z.e z.g z.k
    (growthXY z x y A 0) (-growthXY z x y A 2) (growthXY z x y A 5)
    (growthXY z x y B 0) (-growthXY z x y B 5)
    (growthXY z x y C 3) (-growthXY z x y C 4)
    (-growthXY z x y D 0) (growthXY z x y D 4)
    0 0 0 E2' E3' Γ'
    wa wa' wb wc wd 0 W
    hz.b hz.e hz.g hz.k src0 src2 gA5 gB0 gC3 ?_ (fun h => absurd h (lt_irrefl 0)) ?_ ?_
    (fun h => absurd h (lt_irrefl 0)) (fun _ h => absurd h (lt_irrefl 0)) gD4 ?_
    hwa hwa' hα hwb hwc hwd le_rfl hterm.le (by simpa using hterm) ?_ ?_ ?_ ?_ ?_
  · intro _
    have := source_change hz hx hBx hCx
    rwa [growthXY_ne1 z x y B (by decide), growthXY_ne1 z x y B (by decide)]
  · intro _
    rw [hE2', hE3', hΓ']; field_simp; ring
  · rintro (⟨h, -⟩ | ⟨-, h3⟩)
    · exact absurd h (lt_irrefl 0)
    · rw [hΓ']; exact div_pos (hterms (hE3pos h3)).2 hterm
  · rintro hd he1 (⟨h, -⟩ | ⟨-, h3⟩) hB5 hC4 hD0
    · exact absurd h (lt_irrefl 0)
    · have hhq := (hterms (hE3pos h3)).1
      have hDx := physicalX_of_no1 (hD hd) (by decide)
      have := scalar_step_hq hz hx hBx hCx hDx he1 hhq
        (by rwa [← growthXY_ne1 z x y B (by decide)])
        (by rwa [← growthXY_ne1 z x y C (by decide)])
        (by rwa [← growthXY_ne1 z x y D (by decide)])
      rwa [growthXY_ne1 z x y C (by decide), growthXY_ne1 z x y C (by decide),
        growthXY_ne1 z x y D (by decide), growthXY_ne1 z x y D (by decide)]
  · have h := hsat 0
    rw [hC.resident 0 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (hA' h).resident 0 (by decide)
    have g' := weighted_eq hwg fun h => (hG h).resident 0 (by decide)
    have e' := weighted_eq hwe fun h => (hE h).resident 0 (by decide)
    linarith only [h, a', g', e']
  · have h := hsat 2
    rw [hB.resident 2 (by decide), hC.resident 2 (by decide)] at h
    have d' := weighted_eq hwd fun h => (hD h).resident 2 (by decide)
    linarith only [h, A'2, d', hWE2]
  · have h := hsat 3
    rw [hA.resident 3 (by decide), hB.resident 3 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (hA' h).resident 3 (by decide)
    have d' := weighted_eq hwd fun h => (hD h).resident 3 (by decide)
    linarith only [h, a', d', hWE3]
  · have h := hsat 4
    rw [hA.resident 4 (by decide), hB.resident 4 (by decide)] at h
    have a' := weighted_eq hwa' fun h => (hA' h).resident 4 (by decide)
    have g' := weighted_eq hwg fun h => (hG h).resident 4 (by decide)
    have e' := weighted_eq hwe fun h => (hE h).resident 4 (by decide)
    linarith only [h, a', g', e']
  · have h := hsat 5
    rw [hC.resident 5 (by decide)] at h
    have d' := weighted_eq hwd fun h => (hD h).resident 5 (by decide)
    have g' := weighted_eq hwg fun h => (hG h).resident 5 (by decide)
    have e' := weighted_eq hwe fun h => (hE h).resident 5 (by decide)
    linarith only [h, A'5, d', g', e']

end Maths.SixSpeciesClassification.B01Pooled
