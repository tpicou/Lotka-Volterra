import Maths.SixSpeciesClassification.ProfileAUVWExclusion

set_option autoImplicit false

namespace Maths.SixSpeciesClassification.ProfileAUVWSource39

open ProfileAUVWExclusion ProfileAUVWExclusion.Parameters
open ProfileAUVWExclusion ProfileAUVWExclusion.Data

private theorem first_comparison (p : Parameters) (hp : Positive p) (v : Data p)
    (hS3 : v.S 3=0) (hq : 0 < 1+p.f-p.g)
    (hEB : 0 < v.EB) (hG3 : v.G3 ≤ 0) :
    0 < v.GA ∧ (base p).Q*v.EB < (base p).P*p.f*p.i*v.GA := by
  have hs0:=v.s0; have hs1:=v.s1; have hs2:=v.s2
  have hb0:=v.b0; have hb1:=v.b1; have hb3:=v.b3; have hb4:=v.b4
  simp only [growth,Matrix.cons_val,hS3,v.B2,v.B5,mul_zero] at hs0 hs1 hs2 hb0 hb1 hb3 hb4
  have hr0 : (base p).P*(v.S 0-v.B 0)=(p.a*p.e+p.u)*v.S 2+p.b*(v.B 4-v.S 4)+(p.c+p.a*p.v)*v.S 5 := by
    dsimp [base,ProfileAUVExclusion.Parameters.P]
    linear_combination -hs0-p.a*hs1+hb0+p.a*hb1
  have hr4 : v.GA=p.j*(v.S 0-v.B 0)+(v.B 4-v.S 4) := by
    simp only [GA,growth,Matrix.cons_val]
    linear_combination hb4
  have hr2 : v.EB=p.f*(v.B 3-v.S 3)-v.S 2+p.g*v.S 5 := by
    simp only [EB,growth,Matrix.cons_val,v.B2,v.B5,hS3,mul_zero]
    linear_combination -hs2
  have hr3 : v.G3=p.h*v.S 2+(v.B 3-v.S 3)-p.i*(v.B 4-v.S 4) := by
    simp only [G3,growth,Matrix.cons_val]
    linear_combination hb3
  have hid : (base p).P*p.f*p.i*v.GA-(base p).Q*v.EB =
      (p.f*p.i*p.j*(p.a*p.e+p.u)+(base p).Q*(1+p.f*p.h))*(1+p.f-p.g)+
      (p.f*p.i*p.j*((p.a*p.e+p.u)*p.g+p.c+p.a*p.v)+(base p).Q*p.f*p.h*p.g)*v.S 5-
      (base p).Q*p.f*v.G3 := by
    simp only [hS3,sub_zero] at hr2 hr3
    dsimp [base,ProfileAUVExclusion.Parameters.P,ProfileAUVExclusion.Parameters.Q] at *
    linear_combination p.f*p.i*p.j*hr0+(1+p.a*p.d)*p.f*p.i*hr4-
      (1+p.a*p.d+p.b*p.j)*hr2+(1+p.a*p.d+p.b*p.j)*p.f*hr3-
      (p.f*p.i*p.j*(p.a*p.e+p.u)+(1+p.a*p.d+p.b*p.j)*(1+p.f*p.h))*hs2
  have hP : 0 < (base p).P := add_pos zero_lt_one (mul_pos hp.a hp.d)
  have hQ : 0 < (base p).Q := add_pos hP (mul_pos hp.b hp.j)
  have hfirst : 0 < (p.f*p.i*p.j*(p.a*p.e+p.u)+(base p).Q*(1+p.f*p.h))*(1+p.f-p.g) :=
    mul_pos (add_pos (mul_pos (mul_pos (mul_pos hp.f hp.i) hp.j) (add_pos_of_pos_of_nonneg (mul_pos hp.a hp.e) hp.u))
      (mul_pos hQ (add_pos zero_lt_one (mul_pos hp.f hp.h)))) hq
  have hsecond : 0 ≤ (p.f*p.i*p.j*((p.a*p.e+p.u)*p.g+p.c+p.a*p.v)+(base p).Q*p.f*p.h*p.g)*v.S 5 :=
    mul_nonneg (le_of_lt (add_pos (mul_pos (mul_pos (mul_pos hp.f hp.i) hp.j)
      (add_pos_of_pos_of_nonneg (add_pos (mul_pos (add_pos_of_pos_of_nonneg (mul_pos hp.a hp.e) hp.u) hp.g) hp.c) (mul_nonneg (le_of_lt hp.a) hp.v)))
      (mul_pos (mul_pos (mul_pos hQ hp.f) hp.h) hp.g))) v.S5
  have hthird:=mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hQ hp.f)) hG3
  have hgap : (base p).Q*v.EB < (base p).P*p.f*p.i*v.GA := by
    linarith only [hid,hfirst,hsecond,hthird]
  have hGA := (mul_pos_iff_of_pos_left (mul_pos (mul_pos hP hp.f) hp.i)).mp
    (lt_trans (mul_pos hQ hEB) hgap)
  exact ⟨hGA,hgap⟩

/-- The new convex remainder is derived from actual source/terminal rows.
It does not impose any upper bound on source species5. -/
theorem cross_comparison (p : Parameters) (hp : Positive p) (v : Data p)
    (hS3 : v.S 3=0) (hUA : 0 < v.UA) (hVC : 0 < v.VC)
    (hG3 : v.G3 ≤ 0) (hE0 : v.E0 ≤ 0) :
    0 < v.GC ∧ (base p).P*v.UA < p.a*p.k*v.GC := by
  have hs0:=v.s0; have hs1:=v.s1; have hs2:=v.s2
  have hb0:=v.b0; have hb1:=v.b1; have hb3:=v.b3; have hb4:=v.b4
  have hc2:=v.c2; have hc3:=v.c3; have hc5:=v.c5
  simp only [growth,Matrix.cons_val,hS3,v.B2,v.B5,v.C4,mul_zero] at hs0 hs1 hs2 hb0 hb1 hb3 hb4 hc2 hc3 hc5
  have hP : 0 < (base p).P := add_pos zero_lt_one (mul_pos hp.a hp.d)
  have hQ : 0 < (base p).Q := add_pos hP (mul_pos hp.b hp.j)
  have hH : 0 < p.H := add_pos (add_pos zero_lt_one (mul_pos hp.f hp.h)) (mul_pos (mul_pos hp.g hp.h) hp.l)
  have hshift : (base p).Q*(1-v.B 0)=p.a*p.e+p.a*p.v+p.c+p.u := by
    dsimp [base,ProfileAUVExclusion.Parameters.P,ProfileAUVExclusion.Parameters.Q]
    linear_combination hb0+p.a*hb1-p.b*hb4
  have hshiftpos : 0 < 1-v.B 0 := (mul_pos_iff_of_pos_left hQ).mp
    (hshift ▸ (by have := hp.u; have := hp.v; have := hp.a; have := hp.e; have := hp.c; positivity))
  have hB4 : v.B 4 < 1 := by nlinarith only [hb4,mul_pos hp.j hshiftpos]
  have hVrow : v.G3=p.h*v.S 2+v.B 3+p.i*(v.S 4-v.B 4) := by
    simp only [G3,growth,Matrix.cons_val,hS3]
    linear_combination hb3
  have hV : v.S 4 < 1 := by
    have hneg : p.i*(v.S 4-v.B 4)<0 := by
      have hpos:=mul_pos hp.h v.S2
      linarith only [hVrow,hG3,hpos,v.B3]
    have hdiff : v.S 4-v.B 4<0 := by
      by_contra hn
      have := mul_nonneg (le_of_lt hp.i) (le_of_not_gt hn)
      linarith only [this,hneg]
    linarith only [hdiff,hB4]
  have hC0 : v.C 0 < 1 := by
    have hpos : 0 < 1+v.VC := by linarith
    simp only [VC,growth,Matrix.cons_val,v.C4] at hpos
    have : 0 < p.j*(1-v.C 0) := by nlinarith only [hpos]
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hp.j).mp this)
  have hx : p.h*(v.C 2-v.S 2)=v.C 3+p.i*v.S 4-v.G3 := by
    simp only [G3,growth,Matrix.cons_val,hS3]
    linear_combination hc3
  have hX : 0 < v.C 2-v.S 2 := by
    have hpos:=v.C3
    have hn:=mul_nonneg (le_of_lt hp.i) v.S4
    have hhx : 0 < p.h*(v.C 2-v.S 2) := by linarith only [hx,hpos,hn,hG3]
    exact (mul_pos_iff_of_pos_left hp.h).mp hhx
  have hz : p.g*(v.C 5-v.S 5)=(v.C 2-v.S 2)+p.f*v.C 3 := by
    linear_combination hc2-hs2
  have hZ : 0 < v.C 5-v.S 5 := (mul_pos_iff_of_pos_left hp.g).mp
    (hz ▸ add_pos hX (mul_pos hp.f v.C3))
  have hterminal : p.H*v.C 3=p.H+p.h*p.g*(p.k*(1-v.C 0)+p.w)-p.i := by
    obtain ⟨_,ht,_⟩ := resident_differences p v.C v.C4 v.c2 v.c3 v.c5
    linear_combination ht
  have hbase : p.h*p.g*(p.l*v.C 3+(v.C 5-v.S 5)-p.w*v.S 4)=
      p.H*v.C 3+(p.i-p.h*p.g*p.w)*v.S 4-v.G3 := by
    dsimp [H]
    linear_combination p.h*hz+hx
  have hconvex : p.h*p.g*(p.l*v.C 3+(v.C 5-v.S 5)-p.w*v.S 4)=
      (1-v.S 4)*p.H*v.C 3+v.S 4*(p.H+p.h*p.g*p.k*(1-v.C 0))-v.G3 := by
    linear_combination hbase+v.S 4*hterminal
  have hrem : 0 < p.l*v.C 3+(v.C 5-v.S 5)-p.w*v.S 4 := by
    have hfirst:=mul_pos (mul_pos (sub_pos.mpr hV) hH) v.C3
    have hsecond:=mul_nonneg v.S4 (le_of_lt (add_pos hH
      (mul_pos (mul_pos (mul_pos hp.h hp.g) hp.k) (sub_pos.mpr hC0))))
    have hpos : 0 < p.h*p.g*(p.l*v.C 3+(v.C 5-v.S 5)-p.w*v.S 4) := by
      linarith only [hconvex,hfirst,hsecond,hG3]
    exact (mul_pos_iff_of_pos_left (mul_pos hp.h hp.g)).mp hpos
  have hUAid : v.UA=p.k*(v.S 0-v.C 0)-p.l*v.C 3+p.w*v.S 4-(v.C 5-v.S 5) := by
    simp only [UA,growth,Matrix.cons_val,hS3,mul_zero]
    linear_combination -hc5
  have hUAgt : v.UA < p.k*(v.S 0-v.C 0) := by linarith only [hUAid,hrem]
  have hT : 0 < v.S 0-v.C 0 := (mul_pos_iff_of_pos_left hp.k).mp (lt_trans hUA hUAgt)
  have hGCid : p.a*v.GC=(base p).P*(v.S 0-v.C 0)+p.b*v.S 4+(p.c+p.a*p.v)*(v.C 5-v.S 5)-v.E0+(p.a*p.e+p.u)*(v.C 2-v.S 2) := by
    dsimp [GC,E0,growth,base,ProfileAUVExclusion.Parameters.P]
    simp only [v.C4]
    linear_combination hs0+p.a*hs1
  have hrest : 0 < p.b*v.S 4+(p.c+p.a*p.v)*(v.C 5-v.S 5)-v.E0+(p.a*p.e+p.u)*(v.C 2-v.S 2) := by
    have h1:=mul_nonneg (le_of_lt hp.b) v.S4
    have h2:=mul_pos (add_pos_of_pos_of_nonneg hp.c (mul_nonneg (le_of_lt hp.a) hp.v)) hZ
    have h3:=mul_pos (add_pos_of_pos_of_nonneg (mul_pos hp.a hp.e) hp.u) hX
    linarith only [h1,h2,h3,hE0]
  have hbound : (base p).P*(v.S 0-v.C 0)<p.a*v.GC := by linarith only [hGCid,hrest]
  have hGC := (mul_pos_iff_of_pos_left hp.a).mp (lt_trans (mul_pos hP hT) hbound)
  have hfirst:=mul_lt_mul_of_pos_left hUAgt hP
  have hsecond:=mul_lt_mul_of_pos_left hbound hp.k
  exact ⟨hGC,by nlinarith only [hfirst,hsecond]⟩

/-- Source23/39 aggregate exclusion. The positive intrinsic row2 constant
is explicit; actual physical source23 establishes it in the next theorem. -/
theorem no_saturated (p : Parameters) (hp : Positive p) (v : Data p)
    (hS3 : v.S 3=0) (hq : 0 < 1+p.f-p.g)
    (α β γ η : ℝ) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (hd : 0 < η)
    (hsat : ∀ i, α*growth p v.S i+β*growth p v.B i+
      γ*growth p v.C i+η*growth p v.D i ≤ 0) : False :=
  exclusion_of_source_comparisons p hp v (first_comparison p hp v hS3 hq)
    (fun hUA _ hVC hG3 hE0 => cross_comparison p hp v hS3 hUA hVC hG3 hE0)
    α β γ η ha hb hc hd hsat

/-- No independent intrinsic-growth sign is assumed when an actual physical
source23 resident is supplied. No upper bound on species5 is present. -/
theorem no_saturated_of_source23 (p : Parameters) (hp : Positive p) (v : Data p)
    (hS3 : v.S 3=0) (A23 : State) (hA2 : 0 < A23 2)
    (hA3 : A23 3=0) (hA5 : A23 5=0) (hAr : growth p A23 2=0)
    (α β γ η : ℝ) (ha : 0 < α) (hb : 0 < β) (hc : 0 < γ) (hd : 0 < η)
    (hsat : ∀ i, α*growth p v.S i+β*growth p v.B i+
      γ*growth p v.C i+η*growth p v.D i ≤ 0) : False := by
  have hq : 0 < 1+p.f-p.g := by
    simp only [growth,Matrix.cons_val,hA3,hA5,mul_zero] at hAr
    linarith only [hAr,hA2]
  exact no_saturated p hp v hS3 hq α β γ η ha hb hc hd hsat

end Maths.SixSpeciesClassification.ProfileAUVWSource39
