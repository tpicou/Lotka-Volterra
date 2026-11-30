import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The weight elimination behind the pooled-source exclusion (PROOF.md §3–§6),
stated for real numbers. The face values are normalized growth entries:
`A0 A2 A5` at source 26 (source 27 has row 0 resident, the same row 2 and row 5
equal to `A5+k*A0`), `B0 B5` at 28, `C3 C4` at 37, `D0 D4` at 44, `F0 F2 F3` at 50
and `E2 E3` at 51. Weights `wa wa'` belong to 26 and 27, `wd` to the optional 44 and
`wf we` to the terminals. Every hypothesis is a fact proved for the literal matrix in
the concrete layer, or one of the stated strict gains.

Each step is an exact ring identity together with sign facts for its terms. -/
namespace Maths.SixSpeciesClassification.B01Pooled

/-- The pooled source bracket: weight on 27 only helps, because `k*B0 > B5`. -/
theorem pooled_bracket (k A0 A5 B0 B5 wa wa' wb : ℝ)
    (hA0 : 0<A0) (hB0 : 0<B0) (hKB : B5<k*B0) (hwa' : 0≤wa')
    (hr5 : wa*A5+wa'*(A5+k*A0)≤wb*B5) :
    (wa+wa')*(A0*B5+B0*A5) ≤ B5*(wa*A0+wb*B0) := by
  have key : B5*(wa*A0+wb*B0)-(wa+wa')*(A0*B5+B0*A5)
      = B0*(wb*B5-(wa*A5+wa'*(A5+k*A0)))+wa'*A0*(k*B0-B5) := by ring
  have t1 : 0 ≤ B0*(wb*B5-(wa*A5+wa'*(A5+k*A0))) :=
    mul_nonneg (le_of_lt hB0) (by linarith)
  have t2 : 0 ≤ wa'*A0*(k*B0-B5) :=
    mul_nonneg (mul_nonneg hwa' (le_of_lt hA0)) (by linarith)
  linarith

/-- Row 5 forces `B5 > 0`. -/
theorem row5_B5_pos (k A0 A5 B5 wa wa' wb : ℝ) (hk : 0<k) (hA0 : 0<A0) (hA5 : 0<A5)
    (_hwa : 0≤wa) (hwa' : 0≤wa') (hα : 0<wa+wa') (hwb : 0<wb)
    (hr5 : wa*A5+wa'*(A5+k*A0)≤wb*B5) : 0<B5 := by
  have hlow : (wa+wa')*A5 ≤ wa*A5+wa'*(A5+k*A0) := by
    have : 0 ≤ wa'*(k*A0) := mul_nonneg hwa' (le_of_lt (mul_pos hk hA0))
    nlinarith [this]
  have hpos : 0<(wa+wa')*A5 := mul_pos hα hA5
  by_contra hn
  have : wb*B5≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwb) (le_of_not_gt hn)
  linarith

/-- Row 3 forces a positive terminal row-3 loss. -/
theorem row3_terminal (C3 F3 E3 wc wf we : ℝ) (hC3 : 0<C3) (hwc : 0<wc)
    (hwf : 0≤wf) (hwe : 0≤we) (hr3 : wc*C3-wf*F3-we*E3≤0) :
    (0<wf ∧ 0<F3) ∨ (0<we ∧ 0<E3) := by
  by_contra hn
  push Not at hn
  have h1 : wf*F3≤0 := by
    rcases (lt_or_eq_of_le hwf) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos hwf (hn.1 h)
    · rw [← h]; simp
  have h2 : we*E3≤0 := by
    rcases (lt_or_eq_of_le hwe) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos hwe (hn.2 h)
    · rw [← h]; simp
  have h3 : 0<wc*C3 := mul_pos hwc hC3
  linarith

/-- `g*(row 2)+e*(row 3)`: terminals 50 and 51 contribute the same `Γ`. -/
theorem combined_row (e g A2 C3 F2 F3 E2 E3 Γ wa wa' wc wf we : ℝ)
    (hg : 0<g) (he0 : 0<e) (hΓF : 0<wf → g*F2-e*F3=Γ) (hΓE : 0<we → g*E2-e*E3=Γ)
    (hwf : 0≤wf) (hwe : 0≤we)
    (hr2 : -(wa+wa')*A2+wf*F2+we*E2≤0) (hr3 : wc*C3-wf*F3-we*E3≤0) :
    e*(wc*C3)+(wf+we)*Γ ≤ (wa+wa')*(g*A2) := by
  have hwfΓ : wf*Γ = wf*(g*F2-e*F3) := by
    rcases (lt_or_eq_of_le hwf) with h | h
    · rw [hΓF h]
    · rw [← h]; ring
  have hweΓ : we*Γ = we*(g*E2-e*E3) := by
    rcases (lt_or_eq_of_le hwe) with h | h
    · rw [hΓE h]
    · rw [← h]; ring
  have key : e*(wc*C3)+(wf+we)*Γ-(wa+wa')*(g*A2)
      = g*(-(wa+wa')*A2+wf*F2+we*E2)+e*(wc*C3-wf*F3-we*E3) := by
    linear_combination hwfΓ + hweΓ
  have t1 : g*(-(wa+wa')*A2+wf*F2+we*E2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) hr2
  have t2 : e*(wc*C3-wf*F3-we*E3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt he0) hr3
  linarith

/-- Case 44 present with a terminal 51. -/
theorem case_D_E (b e g A0 A2 A5 B0 B5 C3 C4 D0 D4 Γ wa wa' wb wc wd wf we F0 : ℝ)
    (hb : 0<b) (he0 : 0<e) (hg : 0<g) (hA0 : 1+b≤A0) (hA2u : A2<e-1) (hA5 : 0<A5) (hB0 : 0<B0)
    (hB5 : 0<B5) (hC3 : 0<C3) (hC4 : 0<C4) (hD4 : 0<D4) (hΓ : 0<Γ)
    (hα : 0<wa+wa') (hwc : 0<wc) (hwd : 0<wd) (hwf : 0≤wf) (hwe : 0<we)
    (hF0 : 0≤wf*F0)
    (hbr : (wa+wa')*(A0*B5+B0*A5) ≤ B5*(wa*A0+wb*B0))
    (hcomb : e*(wc*C3)+(wf+we)*Γ ≤ (wa+wa')*(g*A2))
    (hr0 : wa*A0+wb*B0-wd*D0+wf*F0≤0) (hr4 : -wc*C4+wd*D4≤0)
    (hscalar : 1<e → 0<D0 → g*(e-1)*C4*D0 ≤ (e+b)*C3*D4) : False := by
  have hwfwe : 0<(wf+we)*Γ := mul_pos (by linarith) hΓ
  have hgA2 : e*(wc*C3) < (wa+wa')*(g*A2) := by linarith
  have hA2 : 0<A2 := by
    by_contra hn
    have : g*A2≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) (le_of_not_gt hn)
    have : (wa+wa')*(g*A2)≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) this
    have : 0<e*(wc*C3) := by positivity
    linarith
  have he1 : 1<e := by linarith
  have hX : (1+b)*B5 < A0*B5+B0*A5 := by
    have : (1+b)*B5 ≤ A0*B5 := mul_le_mul_of_nonneg_right hA0 (le_of_lt hB5)
    have : 0<B0*A5 := mul_pos hB0 hA5
    linarith
  -- wd*D0 ≥ wa*A0+wb*B0, hence B5*(wd*D0) ≥ α*(A0*B5+B0*A5) > α*(1+b)*B5.
  have hrow0 : wa*A0+wb*B0 ≤ wd*D0 := by linarith
  have h1 : (wa+wa')*((1+b)*B5) < B5*(wd*D0) := by
    have := mul_le_mul_of_nonneg_left hrow0 (le_of_lt hB5)
    have := mul_lt_mul_of_pos_left hX hα
    linarith
  have h1' : (wa+wa')*(1+b) < wd*D0 := by
    have key : B5*(wd*D0)-(wa+wa')*((1+b)*B5) = B5*(wd*D0-(wa+wa')*(1+b)) := by ring
    have : 0<B5*(wd*D0-(wa+wa')*(1+b)) := by linarith
    have := (pos_iff_pos_of_mul_pos this).mp hB5
    linarith
  have hD0 : 0<D0 := by
    have : 0<wd*D0 := by have : 0<(wa+wa')*(1+b) := by positivity
                         linarith
    exact (pos_iff_pos_of_mul_pos this).mp hwd
  have hsc := hscalar he1 hD0
  -- wd*D4 ≤ wc*C4 and α*g*A2 > e*wc*C3 give g*A2*C4*D0 > e*(1+b)*C3*D4.
  have h2 : wd*D4 ≤ wc*C4 := by linarith
  have h4 : (wa+wa')*(1+b)*D4 < wc*C4*D0 := by
    have a1 : (wa+wa')*(1+b)*D4 < wd*D0*D4 := mul_lt_mul_of_pos_right h1' hD4
    have a2 : wd*D4*D0 ≤ wc*C4*D0 := mul_le_mul_of_nonneg_right h2 (le_of_lt hD0)
    have : wd*D0*D4 = wd*D4*D0 := by ring
    linarith
  have h5 : e*(1+b)*C3*D4 < g*A2*C4*D0 := by
    -- multiply hgA2 by (1+b)*D4 and h4 by g*A2, then compare through wc.
    have a1 : e*(wc*C3)*((1+b)*D4) < (wa+wa')*(g*A2)*((1+b)*D4) :=
      mul_lt_mul_of_pos_right hgA2 (by positivity)
    have a2 : (wa+wa')*(1+b)*D4*(g*A2) < wc*C4*D0*(g*A2) :=
      mul_lt_mul_of_pos_right h4 (by positivity)
    have key1 : (wa+wa')*(g*A2)*((1+b)*D4) = (wa+wa')*(1+b)*D4*(g*A2) := by ring
    have hc : wc*(e*(1+b)*C3*D4) < wc*(g*A2*C4*D0) := by
      have : e*(wc*C3)*((1+b)*D4) = wc*(e*(1+b)*C3*D4) := by ring
      have : wc*C4*D0*(g*A2) = wc*(g*A2*C4*D0) := by ring
      linarith
    exact lt_of_mul_lt_mul_left hc (le_of_lt hwc)
  have h6 : g*A2*C4*D0 < g*(e-1)*C4*D0 := by
    have key : g*(e-1)*C4*D0-g*A2*C4*D0 = (g*C4*D0)*(e-1-A2) := by ring
    have : 0<(g*C4*D0)*(e-1-A2) := mul_pos (by positivity) (by linarith)
    linarith
  have h7 : (e+b)*C3*D4 < e*(1+b)*C3*D4 := by
    have key : e*(1+b)*C3*D4-(e+b)*C3*D4 = (C3*D4)*(b*(e-1)) := by ring
    have : 0<(C3*D4)*(b*(e-1)) := mul_pos (by positivity) (mul_pos hb (by linarith))
    linarith
  linarith

/-- Case 44 present with terminal 50 alone. -/
theorem case_D_F (b e g A0 A2 A5 B0 B5 C3 C4 D0 D4 F0 F2 F3 wa wa' wb wc wd wf : ℝ)
    (hb : 0<b) (hg : 0<g) (hA0 : 1+b≤A0) (hA2u : A2<e-1) (hA5 : 0<A5) (hB0 : 0<B0)
    (hB5 : 0<B5) (hC3 : 0<C3) (hC4 : 0<C4) (hD4 : 0<D4)
    (hF2 : 0<F2) (hF3 : 0<F3) (hA2 : 0<A2) (_hwc : 0<wc) (hwd : 0<wd) (hwf : 0<wf)
    (hcomp : (e+b)*F3<g*(A0*F2+A2*F0))
    (hbr : (wa+wa')*(A0*B5+B0*A5) ≤ B5*(wa*A0+wb*B0))
    (hr0 : wa*A0+wb*B0-wd*D0+wf*F0≤0) (hr2 : -(wa+wa')*A2+wf*F2≤0)
    (hr3 : wc*C3-wf*F3≤0) (hr4 : -wc*C4+wd*D4≤0)
    (hscalar : 1<e → 0<D0 → g*(e-1)*C4*D0 ≤ (e+b)*C3*D4) : False := by
  have he1 : 1<e := by linarith
  have hA0p : 0<A0 := by linarith
  have hS : 0<A0*F2+A2*F0 := by
    have : 0<(e+b)*F3 := mul_pos (by linarith) hF3
    by_contra hn
    have : g*(A0*F2+A2*F0)≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) (le_of_not_gt hn)
    linarith
  set Y := B5*(A0*F2+A2*F0)+F2*B0*A5 with hYdef
  have hY : 0<Y := by
    have : 0<B5*(A0*F2+A2*F0) := mul_pos hB5 hS
    have : 0<F2*B0*A5 := by positivity
    linarith
  -- A2*B5*(wd*D0) ≥ wf*Y.
  have hα2 : wf*F2 ≤ (wa+wa')*A2 := by linarith
  have hDD : wf*Y ≤ A2*(B5*(wd*D0)) := by
    have a1 : wf*F2*(A0*B5+B0*A5) ≤ (wa+wa')*A2*(A0*B5+B0*A5) :=
      mul_le_mul_of_nonneg_right hα2 (by positivity)
    have a2 : A2*((wa+wa')*(A0*B5+B0*A5)) ≤ A2*(B5*(wa*A0+wb*B0)) :=
      mul_le_mul_of_nonneg_left hbr (le_of_lt hA2)
    have a3 : A2*(B5*(wa*A0+wb*B0+wf*F0)) ≤ A2*(B5*(wd*D0)) := by
      have : wa*A0+wb*B0+wf*F0 ≤ wd*D0 := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (le_of_lt hB5)) (le_of_lt hA2)
    have key : A2*(B5*(wa*A0+wb*B0+wf*F0)) = A2*(B5*(wa*A0+wb*B0))+wf*(A2*F0*B5) := by ring
    have key2 : wf*Y = wf*F2*(A0*B5+B0*A5)+wf*(A2*F0*B5) := by rw [hYdef]; ring
    have key3 : (wa+wa')*A2*(A0*B5+B0*A5) = A2*((wa+wa')*(A0*B5+B0*A5)) := by ring
    linarith
  have hD0 : 0<D0 := by
    have : 0<wf*Y := mul_pos hwf hY
    by_contra hn
    have : wd*D0≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hwd) (le_of_not_gt hn)
    have : B5*(wd*D0)≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB5) this
    have : A2*(B5*(wd*D0))≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA2) this
    linarith
  have hsc := hscalar he1 hD0
  -- wd ≤ wc*C4/D4 and wc ≤ wf*F3/C3: A2*B5*D0*C4*F3 ≥ C3*D4*Y.
  have h2 : wd*D4 ≤ wc*C4 := by linarith
  have h3 : wc*C3 ≤ wf*F3 := by linarith
  have hchain : wf*(C3*D4*Y) ≤ wf*(A2*B5*D0*C4*F3) := by
    have a1 : wf*Y*(C3*D4) ≤ A2*(B5*(wd*D0))*(C3*D4) := mul_le_mul_of_nonneg_right hDD (by positivity)
    have a2 : A2*B5*D0*C3*(wd*D4) ≤ A2*B5*D0*C3*(wc*C4) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have a3 : A2*B5*D0*C4*(wc*C3) ≤ A2*B5*D0*C4*(wf*F3) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e1 : A2*(B5*(wd*D0))*(C3*D4) = A2*B5*D0*C3*(wd*D4) := by ring
    have e2 : A2*B5*D0*C3*(wc*C4) = A2*B5*D0*C4*(wc*C3) := by ring
    have e3 : A2*B5*D0*C4*(wf*F3) = wf*(A2*B5*D0*C4*F3) := by ring
    have e4 : wf*Y*(C3*D4) = wf*(C3*D4*Y) := by ring
    linarith
  have hchain' : C3*D4*Y ≤ A2*B5*D0*C4*F3 := le_of_mul_le_mul_left hchain hwf
  have hgY : (e+b)*F3*B5 < g*Y := by
    have a1 : (e+b)*F3*B5 < g*(A0*F2+A2*F0)*B5 := mul_lt_mul_of_pos_right hcomp hB5
    have a2 : 0<g*(F2*B0*A5) := by positivity
    have : g*Y = g*(A0*F2+A2*F0)*B5+g*(F2*B0*A5) := by rw [hYdef]; ring
    linarith
  have h5 : (e+b)*C3*D4 < g*A2*C4*D0 := by
    have a1 : C3*D4*((e+b)*F3*B5) < C3*D4*(g*Y) := mul_lt_mul_of_pos_left hgY (by positivity)
    have a2 : C3*D4*(g*Y) ≤ g*(A2*B5*D0*C4*F3) := by
      have := mul_le_mul_of_nonneg_left hchain' (le_of_lt hg)
      linarith [show C3*D4*(g*Y) = g*(C3*D4*Y) by ring]
    have key : (F3*B5)*((e+b)*C3*D4) < (F3*B5)*(g*A2*C4*D0) := by
      have : C3*D4*((e+b)*F3*B5) = (F3*B5)*((e+b)*C3*D4) := by ring
      have : g*(A2*B5*D0*C4*F3) = (F3*B5)*(g*A2*C4*D0) := by ring
      linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  have h6 : g*A2*C4*D0 < g*(e-1)*C4*D0 := by
    have key : g*(e-1)*C4*D0-g*A2*C4*D0 = (g*C4*D0)*(e-1-A2) := by ring
    have : 0<(g*C4*D0)*(e-1-A2) := mul_pos (by positivity) (by linarith)
    linarith
  linarith

/-- Case 44 absent: terminal 50 alone, contradicted by the compensated source. -/
theorem case_noD (b e g A0 A2 A5 B0 B5 F0 F2 F3 wa wa' wb wf : ℝ)
    (hg : 0<g) (hb : 0<b) (hA0 : 1+b≤A0) (hA5 : 0<A5) (hB0 : 0<B0) (hB5 : 0<B5)
    (hF2 : 0<F2) (hF3 : 0<F3) (hA2 : 0<A2) (hwf : 0<wf) (he : 0<e)
    (hcomp : (e+b)*F3<g*(A0*F2+A2*F0))
    (hbr : (wa+wa')*(A0*B5+B0*A5) ≤ B5*(wa*A0+wb*B0))
    (hr0 : wa*A0+wb*B0+wf*F0≤0) (hr2 : -(wa+wa')*A2+wf*F2≤0) : False := by
  have hS : 0<A0*F2+A2*F0 := by
    have : 0<(e+b)*F3 := mul_pos (by linarith) hF3
    by_contra hn
    have : g*(A0*F2+A2*F0)≤0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg) (le_of_not_gt hn)
    linarith
  have hα2 : wf*F2 ≤ (wa+wa')*A2 := by linarith
  have a1 : wf*F2*(A0*B5+B0*A5) ≤ (wa+wa')*A2*(A0*B5+B0*A5) :=
    mul_le_mul_of_nonneg_right hα2 (by have := le_of_lt hB0; have : 0 ≤ A0 := by linarith
                                       positivity)
  have a2 : A2*((wa+wa')*(A0*B5+B0*A5)) ≤ A2*(B5*(wa*A0+wb*B0)) :=
    mul_le_mul_of_nonneg_left hbr (le_of_lt hA2)
  have a3 : A2*(B5*(wa*A0+wb*B0+wf*F0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA2) (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB5) hr0)
  have key : wf*(B5*(A0*F2+A2*F0)+F2*B0*A5)
      = wf*F2*(A0*B5+B0*A5)+(A2*(B5*(wa*A0+wb*B0+wf*F0))-A2*(B5*(wa*A0+wb*B0))) := by ring
  have key3 : (wa+wa')*A2*(A0*B5+B0*A5) = A2*((wa+wa')*(A0*B5+B0*A5)) := by ring
  have hpos : 0<wf*(B5*(A0*F2+A2*F0)+F2*B0*A5) := by
    have : 0<B5*(A0*F2+A2*F0) := mul_pos hB5 hS
    have : 0<F2*B0*A5 := by positivity
    exact mul_pos hwf (by linarith)
  linarith

/-- The pooled-source exclusion in normalized values. -/
theorem pooled_exclusion (b e g k A0 A2 A5 B0 B5 C3 C4 D0 D4 F0 F2 F3 E2 E3 Γ
    wa wa' wb wc wd wf we : ℝ)
    (hb : 0<b) (he0 : 0<e) (hg : 0<g) (hk : 0<k)
    (hA0 : 1+b≤A0) (hA2u : A2<e-1) (hA5 : 0<A5) (hB0 : 0<B0) (hC3 : 0<C3)
    (hKB : 0<B5 → B5<k*B0)
    (hΓF : 0<wf → g*F2-e*F3=Γ) (hΓE : 0<we → g*E2-e*E3=Γ)
    (hΓpos : (0<wf ∧ 0<F3) ∨ (0<we ∧ 0<E3) → 0<Γ)
    (hcomp : 0<wf → 0<A2 → 0<F3 → (e+b)*F3<g*(A0*F2+A2*F0))
    (hF0E : 0<we → 0<wf → 0<F0)
    (hD4 : 0<wd → 0<D4)
    (hscalar : 0<wd → 1<e → ((0<wf ∧ 0<F3) ∨ (0<we ∧ 0<E3)) → 0<B5 → 0<C4 → 0<D0 →
      g*(e-1)*C4*D0 ≤ (e+b)*C3*D4)
    (hwa : 0≤wa) (hwa' : 0≤wa') (hα : 0<wa+wa') (hwb : 0<wb) (hwc : 0<wc)
    (hwd : 0≤wd) (hwf : 0≤wf) (hwe : 0≤we) (hterm : 0<wf+we)
    (hr0 : wa*A0+wb*B0-wd*D0+wf*F0≤0)
    (hr2 : -(wa+wa')*A2+wf*F2+we*E2≤0)
    (hr3 : wc*C3-wf*F3-we*E3≤0)
    (hr4 : -wc*C4+wd*D4≤0)
    (hr5 : wa*A5+wa'*(A5+k*A0)-wb*B5≤0) : False := by
  have hA0p : 0<A0 := by linarith
  have hr5' : wa*A5+wa'*(A5+k*A0)≤wb*B5 := by linarith
  have hB5 := row5_B5_pos k A0 A5 B5 wa wa' wb hk hA0p hA5 hwa hwa' hα hwb hr5'
  have hbr := pooled_bracket k A0 A5 B0 B5 wa wa' wb hA0p hB0 (hKB hB5) hwa' hr5'
  have hterm3 := row3_terminal C3 F3 E3 wc wf we hC3 hwc hwf hwe hr3
  have hΓ := hΓpos hterm3
  rcases (lt_or_eq_of_le hwd) with hwd1 | hwd0
  · have hD4p := hD4 hwd1
    have hC4 : 0<C4 := by
      have : 0<wd*D4 := mul_pos hwd1 hD4p
      have : 0<wc*C4 := by linarith
      exact (pos_iff_pos_of_mul_pos this).mp hwc
    rcases (lt_or_eq_of_le hwe) with hwe1 | hwe0
    · have hcomb := combined_row e g A2 C3 F2 F3 E2 E3 Γ wa wa' wc wf we hg he0 hΓF hΓE hwf hwe hr2 hr3
      have hF0 : 0≤wf*F0 := by
        rcases (lt_or_eq_of_le hwf) with hwf1 | hwf0
        · exact le_of_lt (mul_pos hwf1 (hF0E hwe1 hwf1))
        · rw [← hwf0]; simp
      exact case_D_E b e g A0 A2 A5 B0 B5 C3 C4 D0 D4 Γ wa wa' wb wc wd wf we F0 hb he0 hg hA0 hA2u
        hA5 hB0 hB5 hC3 hC4 hD4p hΓ hα hwc hwd1 hwf hwe1 hF0 hbr hcomb hr0 hr4
        (fun he1 hD0 => hscalar hwd1 he1 hterm3 hB5 hC4 hD0)
    · subst hwe0
      have hwf1 : 0<wf := by linarith
      have hr3' : wc*C3-wf*F3≤0 := by linarith
      have hF3 : 0<F3 := by
        have : 0<wc*C3 := mul_pos hwc hC3
        have : 0<wf*F3 := by linarith
        exact (pos_iff_pos_of_mul_pos this).mp hwf1
      have hF2 : 0<F2 := by
        have hΓF3 : 0<Γ := hΓpos (Or.inl ⟨hwf1,hF3⟩)
        have : 0<g*F2 := by have := mul_pos he0 hF3; have := hΓF hwf1; linarith
        exact (pos_iff_pos_of_mul_pos this).mp hg
      have hr2' : -(wa+wa')*A2+wf*F2≤0 := by linarith
      have hA2 : 0<A2 := by
        have : 0<wf*F2 := mul_pos hwf1 hF2
        have : 0<(wa+wa')*A2 := by linarith
        exact (pos_iff_pos_of_mul_pos this).mp hα
      exact case_D_F b e g A0 A2 A5 B0 B5 C3 C4 D0 D4 F0 F2 F3 wa wa' wb wc wd wf hb hg hA0 hA2u
        hA5 hB0 hB5 hC3 hC4 hD4p hF2 hF3 hA2 hwc hwd1 hwf1 (hcomp hwf1 hA2 hF3) hbr hr0 hr2' hr3' hr4
        (fun he1 hD0 => hscalar hwd1 he1 hterm3 hB5 hC4 hD0)
  · subst hwd0
    have hr0' : wa*A0+wb*B0+wf*F0≤0 := by linarith
    have hneg : wf*F0<0 := by
      have : 0<wb*B0 := mul_pos hwb hB0
      have : 0≤wa*A0 := mul_nonneg hwa (le_of_lt hA0p)
      linarith
    have hwf1 : 0<wf := by
      rcases (lt_or_eq_of_le hwf) with h | h
      · exact h
      · rw [← h] at hneg; simp at hneg
    have hwe0 : we=0 := by
      rcases (lt_or_eq_of_le hwe) with h | h
      · have := mul_pos hwf1 (hF0E h hwf1); linarith
      · exact h.symm
    subst hwe0
    have hF3 : 0<F3 := by
      have : 0<wc*C3 := mul_pos hwc hC3
      have : 0<wf*F3 := by linarith
      exact (pos_iff_pos_of_mul_pos this).mp hwf1
    have hF2 : 0<F2 := by
      have hΓF3 : 0<Γ := hΓpos (Or.inl ⟨hwf1,hF3⟩)
      have : 0<g*F2 := by have := mul_pos he0 hF3; have := hΓF hwf1; linarith
      exact (pos_iff_pos_of_mul_pos this).mp hg
    have hr2' : -(wa+wa')*A2+wf*F2≤0 := by linarith
    have hA2 : 0<A2 := by
      have : 0<wf*F2 := mul_pos hwf1 hF2
      have : 0<(wa+wa')*A2 := by linarith
      exact (pos_iff_pos_of_mul_pos this).mp hα
    exact case_noD b e g A0 A2 A5 B0 B5 F0 F2 F3 wa wa' wb wf hg hb hA0 hA5 hB0 hB5 hF2 hF3 hA2
      hwf1 he0 (hcomp hwf1 hA2 hF3) hbr hr0' hr2'

end Maths.SixSpeciesClassification.B01Pooled
