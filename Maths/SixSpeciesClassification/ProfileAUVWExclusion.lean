import Mathlib.Tactic
import Maths.SixSpeciesClassification.ProfileAUVExclusion

set_option autoImplicit false

namespace Maths.SixSpeciesClassification.ProfileAUVWExclusion

structure Parameters where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  w : ℝ
  u : ℝ
  v : ℝ

structure Positive (p : Parameters) : Prop where
  a : 0 < p.a
  b : 0 < p.b
  c : 0 < p.c
  d : 0 < p.d
  e : 0 < p.e
  f : 0 < p.f
  g : 0 < p.g
  h : 0 < p.h
  i : 0 < p.i
  j : 0 < p.j
  k : 0 < p.k
  l : 0 < p.l
  w : 0 ≤ p.w
  u : 0 ≤ p.u
  v : 0 ≤ p.v

abbrev State := Fin 6 → ℝ

/-- The literal normalized matrix with all three optional magnitudes retained. -/
def growth (p : Parameters) (x : State) : State := ![
  1 - p.a + p.b - p.c - p.u - x 0 + p.a * x 1 + p.u * x 2 - p.b * x 4 + p.c * x 5,
  1 + p.d - p.e - p.v - p.d * x 0 - x 1 + p.e * x 2 + p.v * x 5,
  1 + p.f - p.g - x 2 - p.f * x 3 + p.g * x 5,
  1 - p.h - p.i + p.h * x 2 - x 3 + p.i * x 4,
  1 - p.j + p.j * x 0 - x 4,
  1 + p.k + p.l + p.w - p.k * x 0 - p.l * x 3 - p.w * x 4 - x 5]

namespace Parameters
def H (p : Parameters) : ℝ := 1+p.f*p.h+p.g*p.h*p.l
end Parameters
open Parameters

def matrix (p : Parameters) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-1,p.a,p.u,0,-p.b,p.c;
    -p.d,-1,p.e,0,0,p.v;
    0,0,-1,-p.f,0,p.g;
    0,0,p.h,-1,p.i,0;
    p.j,0,0,0,-1,0;
    -p.k,0,0,-p.l,-p.w,-1]
def intrinsic (p : Parameters) : State := fun i => -∑ j, matrix p i j
theorem growth_eq_perCapita (p : Parameters) (x : State) (i : Fin 6) :
    growth p x i = intrinsic p i + ∑ j, matrix p i j*x j := by
  fin_cases i <;> simp [growth,intrinsic,matrix,Fin.sum_univ_succ] <;> ring

theorem resident_differences (p : Parameters) (x : State)
    (h4 : x 4=0) (h2 : growth p x 2=0) (h3 : growth p x 3=0) (h5 : growth p x 5=0) :
    p.H*(x 2-1)=p.i*(p.f+p.g*p.l)+p.g*(p.k*(1-x 0)+p.w) ∧
    p.H*(x 3-1)=p.h*p.g*(p.k*(1-x 0)+p.w)-p.i ∧
    p.H*(x 5-1)=(1+p.f*p.h)*(p.k*(1-x 0)+p.w)+p.l*p.i := by
  simp only [growth,Matrix.cons_val,h4,mul_zero] at h2 h3 h5
  dsimp [H]
  constructor
  · linear_combination -h2-p.g*h5+(p.f+p.g*p.l)*h3
  constructor
  · linear_combination -p.h*h2-h3-p.h*p.g*h5
  · linear_combination p.l*p.h*h2+p.l*h3-(1+p.f*p.h)*h5

def base (p : Parameters) : ProfileAUVExclusion.Parameters :=
  ⟨p.a,p.b,p.c,p.d,p.e,p.f,p.g,p.h,p.i,p.j,p.k,p.l,p.u,p.v⟩

theorem base_positive (p : Parameters) (hp : Positive p) :
    ProfileAUVExclusion.Positive (base p) := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  constructor <;> assumption

/-- Exact resident and population premises, admitting actual normalized
averages of sources7/15/23 and terminals44/45/46. No missing growth sign
or strict comparison is part of these data. -/
structure Data (p : Parameters) where
  S : State
  B : State
  C : State
  D : State
  S2 : 0 < S 2
  S3 : 0 ≤ S 3
  S4 : 0 ≤ S 4
  S5 : 0 ≤ S 5
  s0 : growth p S 0 = 0
  s1 : growth p S 1 = 0
  s2 : growth p S 2 = 0
  B1 : 0 < B 1
  B3 : 0 < B 3
  B4 : 0 < B 4
  B2 : B 2 = 0
  B5 : B 5 = 0
  b0 : growth p B 0 = 0
  b1 : growth p B 1 = 0
  b3 : growth p B 3 = 0
  b4 : growth p B 4 = 0
  C0 : 0 ≤ C 0
  C1 : 0 ≤ C 1
  C3 : 0 < C 3
  C5 : 0 < C 5
  C4 : C 4 = 0
  c2 : growth p C 2 = 0
  c3 : growth p C 3 = 0
  c5 : growth p C 5 = 0
  D4 : 0 < D 4
  D5 : 0 < D 5
  D1 : D 1 = 0
  D2 : D 2 = 0
  d0 : growth p D 0 = 0
  d3 : growth p D 3 = 0
  d4 : growth p D 4 = 0
  d5 : growth p D 5 = 0

namespace Data
def GA {p : Parameters} (v : Data p) := growth p v.S 4
def UA {p : Parameters} (v : Data p) := -growth p v.S 5
def EB {p : Parameters} (v : Data p) := -growth p v.B 2
def GB {p : Parameters} (v : Data p) := growth p v.B 5
def GC {p : Parameters} (v : Data p) := growth p v.C 1
def VC {p : Parameters} (v : Data p) := -growth p v.C 4
def GD {p : Parameters} (v : Data p) := growth p v.D 2
def ID {p : Parameters} (v : Data p) := -growth p v.D 1
def E0 {p : Parameters} (v : Data p) := growth p v.C 0
def G3 {p : Parameters} (v : Data p) := growth p v.S 3
end Data

open Data

private theorem fixed_formulas (p : Parameters) (v : Data p) :
    (base p).Q * (1-v.B 0) = p.a*p.e+p.a*p.v+p.c+p.u ∧
    v.B 4 = 1-p.j*(1-v.B 0) ∧
    v.B 3 = 1-p.h-p.i*p.j*(1-v.B 0) ∧
    v.GB = 1+(p.k+p.j*p.w)*(1-v.B 0)+p.l*(1-v.B 3) := by
  have h0 := v.b0; have h1 := v.b1; have h3 := v.b3; have h4 := v.b4
  simp only [growth, Matrix.cons_val, v.B2, v.B5, mul_zero] at h0 h1 h3 h4
  dsimp [base, ProfileAUVExclusion.Parameters.Q, ProfileAUVExclusion.Parameters.P]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h0 + p.a*h1 - p.b*h4
  · linear_combination -h4
  · linear_combination -h3-p.i*h4
  · simp only [GB,growth,Matrix.cons_val,v.B5]
    linear_combination p.w*h4

private theorem last_positive (p : Parameters) (hp : Positive p) (v : Data p) :
    0 < v.GD := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  let J := p.k+p.i*p.j*p.l+p.j*p.w
  let N := (base p).N+p.j*p.w*(p.c*(1+p.f*p.h)+p.g*p.u)
  have hden : 0 < 1+p.b*p.j+p.c*J := by dsimp [J]; positivity
  have hN : 0 < N := by
    dsimp [N,base,ProfileAUVExclusion.Parameters.N,ProfileAUVExclusion.Parameters.H]
    positivity
  have h0 := v.d0; have h3 := v.d3; have h4 := v.d4; have h5 := v.d5
  simp only [growth,Matrix.cons_val,v.D1,v.D2,mul_zero] at h0 h3 h4 h5
  have hdelta : (1+p.b*p.j+p.c*J)*(v.D 0-1)=p.c*p.l*p.h-p.a-p.u := by
    dsimp [J]
    linear_combination -h0-p.c*h5+p.c*p.l*h3+(p.b+p.c*p.w+p.c*p.l*p.i)*h4
  have hrate : v.GD = p.H-(p.f*p.i*p.j+p.g*J)*(v.D 0-1) := by
    dsimp [GD,growth,H,J]
    simp only [v.D2]
    linear_combination (p.f+p.g*p.l)*h3-p.g*h5+(p.i*(p.f+p.g*p.l)+p.g*p.w)*h4
  have hid : (1+p.b*p.j+p.c*J)*v.GD=N+p.a*(p.f*p.i*p.j+p.g*J) := by
    dsimp [N,base,ProfileAUVExclusion.Parameters.N,ProfileAUVExclusion.Parameters.H,H,J] at *
    linear_combination (1+p.b*p.j+p.c*(p.k+p.i*p.j*p.l+p.j*p.w))*hrate -
      (p.f*p.i*p.j+p.g*(p.k+p.i*p.j*p.l+p.j*p.w))*hdelta
  exact (mul_pos_iff_of_pos_left hden).mp (hid ▸ (by dsimp [J]; positivity))

private theorem source_bounds (p : Parameters) (hp : Positive p) (v : Data p)
    (hS5 : v.S 5 = 0) (hEB : 0 < v.EB) (hG3 : v.G3 ≤ 0) :
    v.S 3 < 1 ∧ v.S 4 < 1 := by
  obtain ⟨hshift,hb4,hb3,_⟩ := fixed_formulas p v
  have hQ : 0 < (base p).Q := by
    dsimp [base,ProfileAUVExclusion.Parameters.Q,ProfileAUVExclusion.Parameters.P]
    exact add_pos (add_pos zero_lt_one (mul_pos hp.a hp.d)) (mul_pos hp.b hp.j)
  have hshiftpos : 0 < 1-v.B 0 := (mul_pos_iff_of_pos_left hQ).mp
    (hshift ▸ (by have := hp.u; have := hp.v; have := hp.a; have := hp.e; have := hp.c; positivity))
  have hb4lt : v.B 4 < 1 := by nlinarith only [hb4,mul_pos hp.j hshiftpos]
  have hb3lt : v.B 3 < 1 := by
    have := mul_pos hp.i (mul_pos hp.j hshiftpos)
    nlinarith only [hb3,this,hp.h]
  have hs2 := v.s2; have hb3row := v.b3
  simp only [growth,Matrix.cons_val,hS5,v.B2,mul_zero] at hs2 hb3row
  have hid3 : v.EB=p.f*(v.B 3-v.S 3)-v.S 2 := by
    simp only [EB,growth,Matrix.cons_val,v.B2,v.B5,mul_zero]
    linear_combination -hs2
  have hid4 : v.EB=p.f*p.i*(v.B 4-v.S 4)-(1+p.f*p.h)*v.S 2+p.f*v.G3 := by
    dsimp [G3,growth]
    linear_combination hid3-p.f*hb3row
  have hs3 : v.S 3 < v.B 3 := by
    have : 0 < p.f*(v.B 3-v.S 3) := by linarith only [hid3,hEB,v.S2]
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hp.f).mp this)
  have hs4 : v.S 4 < v.B 4 := by
    have hneg := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp.f) hG3
    have hpos : 0 < (1+p.f*p.h)*v.S 2 :=
      mul_pos (add_pos zero_lt_one (mul_pos hp.f hp.h)) v.S2
    have : 0 < p.f*p.i*(v.B 4-v.S 4) := by linarith only [hid4,hEB,hneg,hpos]
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (mul_pos hp.f hp.i)).mp this)
  exact ⟨lt_trans hs3 hb3lt,lt_trans hs4 hb4lt⟩

private theorem first_comparison (p : Parameters) (hp : Positive p) (v : Data p)
    (hS5 : v.S 5 = 0) (hEB : 0 < v.EB) (hG3 : v.G3 ≤ 0) :
    0 < v.GA ∧ (base p).Q*v.EB < (base p).P*p.f*p.i*v.GA := by
  have hs0:=v.s0; have hs1:=v.s1; have hs2:=v.s2
  have hb0:=v.b0; have hb1:=v.b1; have hb3:=v.b3; have hb4:=v.b4
  simp only [growth,Matrix.cons_val,hS5,v.B2,v.B5,mul_zero] at hs0 hs1 hs2 hb0 hb1 hb3 hb4
  apply ProfileAUVExclusion.source_comparison p.a p.b p.d p.e p.f p.h p.i p.j p.u
    (v.S 2) (v.S 0-v.B 0) (v.B 4-v.S 4) (v.B 3-v.S 3) v.GA v.EB v.G3
    hp.a hp.b hp.d hp.e hp.f hp.h hp.i hp.j hp.u v.S2 hEB hG3
  · linear_combination -hs0-p.a*hs1+hb0+p.a*hb1
  · simp only [GA,growth,Matrix.cons_val]
    linear_combination hb4
  · simp only [EB,growth,Matrix.cons_val,v.B2,v.B5,mul_zero]
    linear_combination -hs2
  · simp only [G3,growth,Matrix.cons_val]
    linear_combination hb3

private theorem cross_comparison (p : Parameters) (hp : Positive p) (v : Data p)
    (hS5 : v.S 5 = 0) (hUA : 0 < v.UA) (hEB : 0 < v.EB) (hVC : 0 < v.VC)
    (hG3 : v.G3 ≤ 0) (hE0 : v.E0 ≤ 0) :
    0 < v.GC ∧ (base p).P*v.UA < p.a*p.k*v.GC := by
  obtain ⟨hS3,hS4⟩ := source_bounds p hp v hS5 hEB hG3
  have hs0:=v.s0; have hs1:=v.s1; have hs2:=v.s2
  have hc2:=v.c2; have hc3:=v.c3; have hc5:=v.c5
  simp only [growth,Matrix.cons_val,hS5,v.C4,mul_zero] at hs0 hs1 hs2 hc2 hc3 hc5
  have hC0 : v.C 0 < 1 := by
    have : 0 < p.j*(1-v.C 0) := by
      have hpos : 0 < 1+v.VC := by linarith
      simp only [VC,growth,Matrix.cons_val,v.C4] at hpos
      nlinarith only [hpos]
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hp.j).mp this)
  have hX : 0 < v.C 2-v.S 2 := by
    have hid : (1+p.f*p.h)*(v.C 2-v.S 2)=p.g*v.C 5+p.f*p.i*v.S 4-p.f*v.G3 := by
      dsimp [G3,growth]
      linear_combination -hc2+hs2+p.f*hc3
    have hn : 0 ≤ -v.G3 := neg_nonneg.mpr hG3
    have hright : 0 < p.g*v.C 5+p.f*p.i*v.S 4-p.f*v.G3 := by
      have hg:=hp.g; have hf:=hp.f; have hi:=hp.i; have hC5:=v.C5; have hS4:=v.S4
      nlinarith [mul_pos hg hC5,mul_nonneg (le_of_lt (mul_pos hf hi)) hS4,mul_nonneg (le_of_lt hf) hn]
    exact (mul_pos_iff_of_pos_left (add_pos zero_lt_one (mul_pos hp.f hp.h))).mp (hid ▸ hright)
  have hrem : 0 < p.l*(v.C 3-v.S 3)+v.C 5-p.w*v.S 4 := by
    have hid : p.l*(v.C 3-v.S 3)+v.C 5-p.w*v.S 4 =
        1+p.k*(1-v.C 0)+p.l*(1-v.S 3)+p.w*(1-v.S 4) := by
      linear_combination -hc5
    rw [hid]
    have h1:=mul_pos hp.k (sub_pos.mpr hC0)
    have h2:=mul_pos hp.l (sub_pos.mpr hS3)
    have h3:=mul_nonneg hp.w (le_of_lt (sub_pos.mpr hS4))
    linarith
  have hUA : v.UA < p.k*(v.S 0-v.C 0) := by
    have hid : v.UA=p.k*(v.S 0-v.C 0)-p.l*(v.C 3-v.S 3)+p.w*v.S 4-v.C 5 := by
      simp only [UA,growth,Matrix.cons_val,hS5]
      linear_combination -hc5
    linarith only [hid,hrem]
  have hT : 0 < v.S 0-v.C 0 := (mul_pos_iff_of_pos_left hp.k).mp (lt_trans ‹0 < v.UA› hUA)
  have hGCid : p.a*v.GC=(base p).P*(v.S 0-v.C 0)+p.b*v.S 4+(p.c+p.a*p.v)*v.C 5-v.E0+(p.a*p.e+p.u)*(v.C 2-v.S 2) := by
    dsimp [GC,E0,growth,base,ProfileAUVExclusion.Parameters.P]
    simp only [v.C4]
    linear_combination hs0+p.a*hs1
  have hP : 0 < (base p).P := add_pos zero_lt_one (mul_pos hp.a hp.d)
  have hrest : 0 < p.b*v.S 4+(p.c+p.a*p.v)*v.C 5-v.E0+(p.a*p.e+p.u)*(v.C 2-v.S 2) := by
    have h1:=mul_nonneg (le_of_lt hp.b) v.S4
    have h2:=mul_pos (add_pos_of_pos_of_nonneg hp.c (mul_nonneg (le_of_lt hp.a) hp.v)) v.C5
    have h3:=mul_pos (add_pos_of_pos_of_nonneg (mul_pos hp.a hp.e) hp.u) hX
    linarith
  have hGCbound : (base p).P*(v.S 0-v.C 0)<p.a*v.GC := by linarith only [hGCid,hrest]
  have hGC := (mul_pos_iff_of_pos_left hp.a).mp (lt_trans (mul_pos hP hT) hGCbound)
  have hfirst:=mul_lt_mul_of_pos_left hUA hP
  have hsecond:=mul_lt_mul_of_pos_left hGCbound hp.k
  exact ⟨hGC,by nlinarith only [hfirst,hsecond]⟩

private theorem terminal_comparison (p : Parameters) (hp : Positive p) (v : Data p)
    (hE0 : v.E0 ≤ 0) : (base p).L*v.VC < p.j*(base p).theta*v.GD := by
  have hd0:=v.d0; have hd3:=v.d3; have hd4:=v.d4; have hd5:=v.d5
  have hc2:=v.c2; have hc3:=v.c3; have hc5:=v.c5
  simp only [growth,Matrix.cons_val,v.D1,v.D2,v.C4,mul_zero] at hd0 hd3 hd4 hd5 hc2 hc3 hc5
  have h3 : v.D 3-v.C 3=p.i*v.D 4-p.h*v.C 2 := by
    linear_combination -hd3+hc3
  have h5 : v.D 5-v.C 5 = -p.k*(v.D 0-v.C 0)-p.l*(v.D 3-v.C 3)-p.w*v.D 4 := by
    linear_combination -hd5+hc5
  have hEc0 : v.E0=(v.D 0-v.C 0)+p.a*v.C 1+p.b*v.D 4-p.c*(v.D 5-v.C 5)+p.u*v.C 2 := by
    simp only [E0,growth,Matrix.cons_val,v.C4,mul_zero]
    linear_combination hd0
  have hGD0 : v.GD=v.C 2-p.f*(v.D 3-v.C 3)+p.g*(v.D 5-v.C 5) := by
    simp only [GD,growth,Matrix.cons_val,v.D2]
    linear_combination hc2
  have hEc : v.E0=(base p).K*(v.D 0-v.C 0)+p.a*v.C 1-(base p).theta*v.C 2+
      (p.b+p.c*(p.l*p.i+p.w))*v.D 4 := by
    dsimp [base,ProfileAUVExclusion.Parameters.K,ProfileAUVExclusion.Parameters.theta]
    linear_combination hEc0-p.c*h5+p.c*p.l*h3
  have hGD : v.GD=p.H*v.C 2-(p.i*(p.f+p.g*p.l)+p.g*p.w)*v.D 4-p.g*p.k*(v.D 0-v.C 0) := by
    dsimp [H]
    linear_combination hGD0-(p.f+p.g*p.l)*h3+p.g*h5
  have hVC : v.VC=p.j*(v.D 0-v.C 0)-v.D 4 := by
    simp only [VC,growth,Matrix.cons_val,v.C4]
    linear_combination -hd4
  let N := (base p).N+p.j*p.w*(p.c*(1+p.f*p.h)+p.g*p.u)
  have hid : (base p).K*(p.j*(base p).theta*v.GD-(base p).L*v.VC)=
      (base p).K*N*v.D 4+p.j*p.a*(base p).K*p.H*v.C 1-p.j*(base p).K*p.H*v.E0 := by
    dsimp [N,base,ProfileAUVExclusion.Parameters.K,ProfileAUVExclusion.Parameters.L,
      ProfileAUVExclusion.Parameters.N,ProfileAUVExclusion.Parameters.H,ProfileAUVExclusion.Parameters.theta,H] at *
    linear_combination (1+p.c*p.k)*p.j*(p.c*p.l*p.h-p.u)*hGD-
      (1+p.c*p.k)*((1+p.c*p.k)*(1+p.f*p.h)+p.g*p.h*p.l+p.g*p.k*p.u)*hVC+
      p.j*(1+p.c*p.k)*(1+p.f*p.h+p.g*p.h*p.l)*hEc
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  have hK : 0 < (base p).K := by dsimp [base,ProfileAUVExclusion.Parameters.K]; positivity
  have hH : 0 < p.H := by dsimp [H]; positivity
  have hN : 0 < N := by dsimp [N,base,ProfileAUVExclusion.Parameters.N,ProfileAUVExclusion.Parameters.H]; positivity
  have hfirst := mul_pos (mul_pos hK hN) v.D4
  have hsecond := mul_nonneg (le_of_lt (mul_pos (mul_pos (mul_pos hj ha) hK) hH)) v.C1
  have hthird := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos (mul_pos hj hK) hH)) hE0
  have hpos : 0 < (base p).K*(p.j*(base p).theta*v.GD-(base p).L*v.VC) := by linarith only [hid,hfirst,hsecond,hthird]
  have := sub_pos.mp ((mul_pos_iff_of_pos_left hK).mp hpos)
  simpa [base,ProfileAUVExclusion.Parameters.theta,mul_assoc] using this

private theorem fixed_comparison (p : Parameters) (hp : Positive p) (v : Data p)
    (hID : 0 < v.ID) : p.a*(base p).M*v.ID < (base p).Q*v.GB := by
  have hb0:=v.b0; have hb1:=v.b1; have hb3:=v.b3; have hb4:=v.b4
  have hd0:=v.d0; have hd3:=v.d3; have hd4:=v.d4; have hd5:=v.d5
  simp only [growth,Matrix.cons_val,v.B2,v.B5,v.D1,v.D2,mul_zero] at hb0 hb1 hb3 hb4 hd0 hd3 hd4 hd5
  have hGB : v.GB=((base p).M+p.j*p.w)*(v.D 0-v.B 0)+v.D 5 := by
    simp only [GB,growth,Matrix.cons_val,v.B5]
    dsimp [base,ProfileAUVExclusion.Parameters.M]
    linear_combination hd5-p.l*hd3+p.l*hb3-(p.w+p.l*p.i)*hd4+(p.w+p.l*p.i)*hb4
  have hid : v.ID=p.d*(v.D 0-v.B 0)-v.B 1-p.v*v.D 5 := by
    simp only [ID,growth,Matrix.cons_val,v.D1,v.D2,mul_zero]
    linear_combination -hb1
  have hrow : p.c*v.D 5=p.a*v.B 1+(1+p.b*p.j)*(v.D 0-v.B 0) := by
    linear_combination hd0-hb0-p.b*hd4+p.b*hb4
  have hT : 0 < v.D 0-v.B 0 := (mul_pos_iff_of_pos_left hp.d).mp (by have hn := mul_nonneg hp.v (le_of_lt v.D5); linarith only [hid,hID,v.B1,hn])
  have hgap : (base p).Q*v.GB-p.a*(base p).M*v.ID =
      ((base p).Q+(p.c+p.a*p.v)*(base p).M)*v.D 5+(base p).Q*p.j*p.w*(v.D 0-v.B 0) := by
    dsimp [base,ProfileAUVExclusion.Parameters.Q,ProfileAUVExclusion.Parameters.P,ProfileAUVExclusion.Parameters.M] at *
    linear_combination (1+p.a*p.d+p.b*p.j)*hGB-p.a*(p.k+p.i*p.j*p.l)*hid-(p.k+p.i*p.j*p.l)*hrow
  have hQ : 0 < (base p).Q := by
    dsimp [base,ProfileAUVExclusion.Parameters.Q,ProfileAUVExclusion.Parameters.P]
    exact add_pos (add_pos zero_lt_one (mul_pos hp.a hp.d)) (mul_pos hp.b hp.j)
  have hM : 0 < (base p).M := add_pos hp.k (mul_pos (mul_pos hp.i hp.j) hp.l)
  have hpositive := mul_pos (add_pos hQ (mul_pos (add_pos_of_pos_of_nonneg hp.c (mul_nonneg (le_of_lt hp.a) hp.v)) hM)) v.D5
  have hnonneg := mul_nonneg (mul_nonneg (le_of_lt (mul_pos hQ hp.j)) hp.w) (le_of_lt hT)
  exact sub_pos.mp (hgap ▸ add_pos_of_pos_of_nonneg hpositive hnonneg)

private theorem four_product_le (a b c d A B C D : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : a ≤ A) (h2 : b ≤ B) (h3 : c ≤ C) (h4 : d ≤ D) :
    a*b*c*d ≤ A*B*C*D := by
  have hA := le_trans ha h1
  have hC := le_trans hc h3
  have hAB := le_trans (mul_le_mul_of_nonneg_right h1 hb) (mul_le_mul_of_nonneg_left h2 hA)
  have hCD := le_trans (mul_le_mul_of_nonneg_right h3 hd) (mul_le_mul_of_nonneg_left h4 hC)
  have hprod := le_trans (mul_le_mul_of_nonneg_right hAB (mul_nonneg hc hd))
    (mul_le_mul_of_nonneg_left hCD (mul_nonneg hA (le_trans hb h2)))
  simpa only [mul_assoc] using hprod

/-- Shared actual fixed/terminal argument. Consumers prove the two source
comparison functions from the relevant literal resident data. -/
theorem exclusion_of_source_comparisons (p : Parameters) (hp : Positive p) (v : Data p)
    (first : 0 < v.EB → v.G3 ≤ 0 →
      0 < v.GA ∧ (base p).Q*v.EB < (base p).P*p.f*p.i*v.GA)
    (cross : 0 < v.UA → 0 < v.EB → 0 < v.VC → v.G3 ≤ 0 → v.E0 ≤ 0 →
      0 < v.GC ∧ (base p).P*v.UA < p.a*p.k*v.GC)
    (α β γ η : ℝ) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (hd : 0 < η)
    (hsat : ∀ i, α*growth p v.S i+β*growth p v.B i+
      γ*growth p v.C i+η*growth p v.D i ≤ 0) : False := by
  have h0:=hsat 0; have h1:=hsat 1; have h2:=hsat 2
  have h3:=hsat 3; have h4:=hsat 4; have h5:=hsat 5
  simp only [v.s0,v.b0,v.d0,mul_zero,zero_add,add_zero] at h0
  simp only [v.s1,v.b1,mul_zero,zero_add] at h1
  simp only [v.s2,v.c2,mul_zero,zero_add,add_zero] at h2
  simp only [v.b3,v.c3,v.d3,mul_zero,add_zero] at h3
  simp only [v.b4,v.d4,mul_zero,add_zero] at h4
  simp only [v.c5,v.d5,mul_zero,add_zero] at h5
  change γ*v.E0 ≤ 0 at h0
  change α*v.G3 ≤ 0 at h3
  have hE0 : v.E0 ≤ 0 := by
    by_contra hn
    have := mul_pos hc (lt_of_not_ge hn)
    linarith only [this,h0]
  have hG3 : v.G3 ≤ 0 := by
    by_contra hn
    have := mul_pos ha (lt_of_not_ge hn)
    linarith only [this,h3]
  have hs1 : γ*v.GC ≤ η*v.ID := by dsimp [GC,ID]; linarith only [h1]
  have hs2 : η*v.GD ≤ β*v.EB := by dsimp [GD,EB]; linarith only [h2]
  have hs4 : α*v.GA ≤ γ*v.VC := by dsimp [GA,VC]; linarith only [h4]
  have hs5 : β*v.GB ≤ α*v.UA := by dsimp [GB,UA]; linarith only [h5]
  obtain ⟨hshift,_,hb3,hGBid⟩ := fixed_formulas p v
  have hQ : 0 < (base p).Q := by
    dsimp [base,ProfileAUVExclusion.Parameters.Q,ProfileAUVExclusion.Parameters.P]
    exact add_pos (add_pos zero_lt_one (mul_pos hp.a hp.d)) (mul_pos hp.b hp.j)
  have hp0 : 0 < 1-v.B 0 := (mul_pos_iff_of_pos_left hQ).mp
    (hshift ▸ (by have := hp.u; have := hp.v; have := hp.a; have := hp.e; have := hp.c; positivity))
  have hb3lt : v.B 3 < 1 := by
    have hh:=hp.h
    have ht:=mul_pos (mul_pos hp.i hp.j) hp0
    linarith only [hb3,hh,ht]
  have hGB : 0 < v.GB := by
    rw [hGBid]
    have ht:=mul_pos (add_pos_of_pos_of_nonneg hp.k (mul_nonneg (le_of_lt hp.j) hp.w)) hp0
    have hl:=mul_pos hp.l (sub_pos.mpr hb3lt)
    linarith
  have hGD := last_positive p hp v
  have hUA : 0 < v.UA := (mul_pos_iff_of_pos_left ha).mp (lt_of_lt_of_le (mul_pos hb hGB) hs5)
  have hEB : 0 < v.EB := (mul_pos_iff_of_pos_left hb).mp (lt_of_lt_of_le (mul_pos hd hGD) hs2)
  obtain ⟨hGA,hfirst⟩ := first hEB hG3
  have hVC : 0 < v.VC := (mul_pos_iff_of_pos_left hc).mp (lt_of_lt_of_le (mul_pos ha hGA) hs4)
  obtain ⟨hGC,hthird⟩ := cross hUA hEB hVC hG3 hE0
  have hID : 0 < v.ID := (mul_pos_iff_of_pos_left hd).mp (lt_of_lt_of_le (mul_pos hc hGC) hs1)
  have hsecond:=terminal_comparison p hp v hE0
  have hfourth:=fixed_comparison p hp v hID
  have hm := four_product_le (α*v.GA) (η*v.GD) (γ*v.GC) (β*v.GB)
    (γ*v.VC) (β*v.EB) (η*v.ID) (α*v.UA)
    (le_of_lt (mul_pos ha hGA)) (le_of_lt (mul_pos hd hGD))
    (le_of_lt (mul_pos hc hGC)) (le_of_lt (mul_pos hb hGB)) hs4 hs2 hs1 hs5
  have hn : (α*β*γ*η)*(v.GA*v.GD*v.GC*v.GB) ≤ (α*β*γ*η)*(v.EB*v.VC*v.UA*v.ID) := by
    convert hm using 1 <;> ring
  have hproduct := (mul_le_mul_iff_right₀ (mul_pos (mul_pos (mul_pos ha hb) hc) hd)).mp hn
  have hL : 0 < (base p).L := by
    have ha:=hp.a; have hc:=hp.c; have hf:=hp.f; have hg:=hp.g
    have hh:=hp.h; have hk:=hp.k; have hl:=hp.l; have hu:=hp.u
    dsimp [base,ProfileAUVExclusion.Parameters.L,ProfileAUVExclusion.Parameters.K]
    positivity
  have htheta : 0 < (base p).theta := by
    have hpos := lt_trans (mul_pos hL hVC) hsecond
    have hjtheta := (mul_pos_iff_of_pos_right hGD).mp hpos
    exact (mul_pos_iff_of_pos_left hp.j).mp hjtheta
  exact ProfileAUVExclusion.strict_product_exclusion (base p) (base_positive p hp) htheta
    v.GA v.UA v.EB v.GB v.GC v.VC v.GD v.ID
    hGA hUA hEB hGB hGC hVC hGD hID hfirst hsecond hthird hfourth hproduct

/-- The full six-row local exclusion for the actual u/v/w resident data.
The source pool is any nonnegative resident average with species5 absent.
Every required missing growth sign and comparison is derived internally. -/
theorem no_saturated (p : Parameters) (hp : Positive p) (v : Data p)
    (hS5 : v.S 5 = 0) (α β γ η : ℝ)
    (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (hd : 0 < η)
    (hsat : ∀ i, α*growth p v.S i+β*growth p v.B i+
      γ*growth p v.C i+η*growth p v.D i ≤ 0) : False :=
  exclusion_of_source_comparisons p hp v (first_comparison p hp v hS5)
    (cross_comparison p hp v hS5) α β γ η ha hb hc hd hsat

end Maths.SixSpeciesClassification.ProfileAUVWExclusion
