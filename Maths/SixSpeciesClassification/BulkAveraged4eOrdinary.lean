import Maths.SixSpeciesClassification.BulkAveraged4eTerminal
import Maths.SixSpeciesClassification.BulkAveraged4eMixtures

namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section
open Parameters ReducedMixture

theorem source45_bounds (p : Parameters) (hp : Positive p) (x : State)
    (hx : FacePhysical p 45 x) :
    0<1-x 3 ∧ 0<1-x 3+p.g*(x 2-1) := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz4] at h2 h3
  have hid : (1+p.d*p.g)*(1-x 3)=p.f+p.e*p.g := by
    linear_combination p.g*h2+h3
  have hd:=hp.d; have hg:=hp.g; have he:=hp.e; have hf:=hp.f
  have hprod : 0<(1+p.d*p.g)*(1-x 3) := by rw [hid]; positivity
  have hH := (mul_pos_iff_of_pos_left (by positivity : 0<1+p.d*p.g)).mp hprod
  exact ⟨hH,by linarith only [h3,hf]⟩

theorem ordinary_mean_bounds (p : Parameters) (hp : Positive p) (v : Mixture p 45) :
    0<1-v.source.mean 3 ∧ 0<1-v.source.mean 3+p.g*(v.source.mean 2-1) := by
  have hg := (face43_bounds p hp v.fixed43 v.physical43).2.2.2.1
  have first (x : State) (hx3 : x 3=0) (hx2 : 0<x 2) :
      0<1-x 3 ∧ 0<1-x 3+p.g*(x 2-1) := by
    rw [hx3]
    have hpositive := mul_pos hp.g hx2
    constructor
    · norm_num
    · nlinarith only [hg,hpositive]
  have bx (hw : 0<v.source.weights.s) :=
    first v.source.x ((v.source.physicalX hw).absent 3 (by decide))
      ((v.source.physicalX hw).positive 2 (by decide))
  have by' (hw : 0<v.source.weights.t) :=
    first v.source.y ((v.source.physicalY hw).absent 3 (by decide))
      ((v.source.physicalY hw).positive 2 (by decide))
  have bz (hw : 0<v.source.weights.u) := source45_bounds p hp v.source.z (v.source.physicalZ hw)
  have hH := blend_positive v.source.weights (1-v.source.x 3) (1-v.source.y 3) (1-v.source.z 3)
    (fun h => (bx h).1) (fun h => (by' h).1) (fun h => (bz h).1)
  have hG := blend_positive v.source.weights
    (1-v.source.x 3+p.g*(v.source.x 2-1))
    (1-v.source.y 3+p.g*(v.source.y 2-1))
    (1-v.source.z 3+p.g*(v.source.z 2-1))
    (fun h => (bx h).2) (fun h => (by' h).2) (fun h => (bz h).2)
  have heqH : 1-v.source.mean 3=v.source.weights.s*(1-v.source.x 3)+
      v.source.weights.t*(1-v.source.y 3)+v.source.weights.u*(1-v.source.z 3) := by
    dsimp [FaceBlock.mean,blend]
    linear_combination -v.source.weights.normalized
  have heqG : 1-v.source.mean 3+p.g*(v.source.mean 2-1)=
      v.source.weights.s*(1-v.source.x 3+p.g*(v.source.x 2-1))+
      v.source.weights.t*(1-v.source.y 3+p.g*(v.source.y 2-1))+
      v.source.weights.u*(1-v.source.z 3+p.g*(v.source.z 2-1)) := by
    dsimp [FaceBlock.mean,blend]
    linear_combination -(1-p.g)*v.source.weights.normalized
  exact ⟨heqH ▸ hH,heqG ▸ hG⟩

/-- Ordinary-source comparison extracted from the actual source mean and
the original saturated rows. No source loss or gain sign is assumed. -/
theorem ordinary_source_bounds (p : Parameters) (hp : Positive p) (v : ReducedMixture p)
    (h4 : v.source 4=0) (hgamma : 0≤v.source 1)
    (hH : 0<1-v.source 3) (hHs : 0<1-v.source 3+p.g*(v.source 2-1)) :
    0<v.GA ∧ v.UA<p.alpha*v.GA ∧ p.e<p.d*p.f := by
  let H := 1-v.source 3
  let gamma := v.source 1
  let s := v.source 2-1
  let shift := v.source 5-1
  have hres := v.source2
  have h05 := normalized_row05 p hp v.source
  rw [v.source0,v.source5,h4] at h05
  simp only [mul_zero,zero_div,zero_add,zero_sub,mul_neg_one] at h05
  have hsdef : s=p.d*H-p.e := by
    simp [growth,h4] at hres
    dsimp [s,H]
    nlinarith only [hres]
  have hshift : shift=p.q*s-p.zeta := by
    dsimp [shift,s]
    nlinarith only [h05]
  have hGAeq : v.GA=1+p.v*s+p.c*shift-gamma := by
    dsimp [GA,s,shift,gamma]
    simp [growth]
    ring
  have hUAeq : v.UA=p.j*shift-1-p.h-p.i*H+p.h*gamma := by
    dsimp [UA,shift,H,gamma]
    simp [growth,h4]
    ring
  have hg3eq : growth p v.source 3=H-p.f+p.f*gamma+p.g*s := by
    dsimp [H,gamma,s]
    simp [growth]
    ring
  have hg3 := v.source_row3
  have hUA := source_loss_positive hp v
  obtain ⟨_,hq,hzeta,halpha,_,_,hT,_,_,_,_⟩ := parameter_signs p hp
  have hf:=hp.f; have hi:=hp.i; have hj:=hp.j; have hh:=hp.h; have hd:=hp.d; have hg:=hp.g
  have hgamma1 : gamma<1 := by
    have hfgamma : 0<p.f*(1-gamma) := by
      dsimp [H,s] at hg3eq
      nlinarith only [hg3,hg3eq,hHs]
    have := (mul_pos_iff_of_pos_left hf).mp hfgamma
    linarith only [this]
  have hUAless : v.UA<p.j*shift-1-p.i*H := by
    have hstrict := mul_pos hh (sub_pos.mpr hgamma1)
    nlinarith only [hUAeq,hstrict]
  have hshiftpos : 0<shift := by
    have hiH : 0<p.i*H := mul_pos hi hH
    have hprod : 0<p.j*shift := by linarith only [hUAless,hUA,hiH]
    exact (mul_pos_iff_of_pos_left hj).mp hprod
  have hs : 0<s := by
    have hprod : 0<p.q*s := by linarith only [hshift,hshiftpos,hzeta]
    exact (mul_pos_iff_of_pos_left hq).mp hprod
  have hjdef : p.c*p.alpha=p.j := by dsimp [alpha]; field_simp [hp.c.ne']
  have hgap : p.alpha*v.GA-v.UA=
      1+p.i*H+p.T*(1-gamma)+p.alpha*p.v*s := by
    dsimp [T]
    linear_combination p.alpha*hGAeq-hUAeq+shift*hjdef
  have hgapPos : 0<p.alpha*v.GA-v.UA := by
    rw [hgap]
    have hgam := sub_pos.mpr hgamma1
    have hv:=hp.v
    positivity
  have hsource : v.UA<p.alpha*v.GA := sub_pos.mp hgapPos
  have hGA : 0<v.GA := (mul_pos_iff_of_pos_left halpha).mp (lt_trans hUA hsource)
  have hdfid : p.d*p.f-p.e=(1+p.d*p.g)*s+p.d*p.f*gamma-p.d*growth p v.source 3 := by
    linear_combination -hsdef+p.d*hg3eq
  have hdf : p.e<p.d*p.f := by
    have hnonneg : 0≤ -(p.d*growth p v.source 3) := neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos hd.le hg3)
    have hpos : 0<(1+p.d*p.g)*s+p.d*p.f*gamma-p.d*growth p v.source 3 := by
      have hgam : 0≤gamma := hgamma
      have hp1 : 0<(1+p.d*p.g)*s := by positivity
      have hp2 : 0≤p.d*p.f*gamma := by positivity
      linarith only [hp1,hp2,hnonneg]
    exact sub_pos.mp (hdfid ▸ hpos)
  exact ⟨hGA,hsource,hdf⟩

/-- All49 ordinary source/terminal families, including every optional-zero
coefficient and every zero weight on an unselected face. -/
theorem ordinary_exclusion (p : Parameters) (hp : Positive p) (v : Mixture p 45) : False := by
  let r := v.reduced (by decide) (by decide) (by decide)
  have h4 : r.source 4=0 := v.source.absent 4 (by decide) (by decide) (by decide)
  have hgamma : 0≤r.source 1 := v.source.nonneg 1
  obtain ⟨hH,hHs⟩ := ordinary_mean_bounds p hp v
  obtain ⟨hGA,hsource,hdf⟩ := ordinary_source_bounds p hp r h4 hgamma hH hHs
  exact r.reduced_exclusion hp hGA hsource hdf

end
end Maths.SixSpeciesClassification.BulkAveraged4e
