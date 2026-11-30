import Maths.SixSpeciesClassification.BulkAveraged4eTerminal
import Maths.SixSpeciesClassification.BulkAveraged4eMixtures

namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section
open Parameters

namespace Source53
def s (p : Parameters) : ℝ := p.d-p.e
def P0 (p : Parameters) : ℝ := 1+p.g*s p
def F (p : Parameters) : ℝ := p.f-P0 p
def R0 (p : Parameters) : ℝ := p.c*p.q
def G (p : Parameters) : ℝ := 1+p.r*s p-p.z
def U (p : Parameters) : ℝ := p.alpha*(R0 p*s p-p.z)-1-p.h-p.i
def H (p : Parameters) : ℝ := p.r*p.e+p.z
def D (p : Parameters) : ℝ := 1+p.alpha*(R0 p*p.e+p.z)

theorem signs (p : Parameters) (hp : Positive p) : 0<R0 p ∧ 0<H p ∧ 0<D p := by
  obtain ⟨_,hq,_,ha,hr,hz,_,_,_,_,_⟩ := parameter_signs p hp
  have hc:=hp.c; have he:=hp.e
  dsimp [R0,H,D]
  exact ⟨by positivity,by positivity,by positivity⟩

/-- Rates derived from the literal resident equations, with coordinate3 absent. -/
theorem rates (p : Parameters) (hp : Positive p) (x : State)
    (h0 : growth p x 0=0) (h2 : growth p x 2=0)
    (h5 : growth p x 5=0) (hz3 : x 3=0) :
    growth p x 1=G p+H p*x 4-x 1 ∧
    growth p x 3= -F p+p.f*x 1+p.g*p.e*x 4 ∧
    -growth p x 4=U p+p.h*x 1+D p*x 4 := by
  have h05 := normalized_row05 p hp x
  rw [h0,h5] at h05
  simp only [mul_zero,zero_div,zero_add] at h05
  have h2' := h2
  simp [growth,hz3] at h2'
  have hx2 : x 2=1+s p+p.e*x 4 := by dsimp [s]; linarith only [h2']
  rw [hx2] at h05
  have hx5 : x 5-1=p.q*s p-p.zeta+(p.q*p.e+p.zeta)*x 4 := by
    nlinarith only [h05]
  have hj : p.c*p.alpha=p.j := by dsimp [alpha]; field_simp [hp.c.ne']
  refine ⟨?_,?_,?_⟩
  · simp only [growth,Matrix.cons_val_one,Matrix.cons_val_zero]
    dsimp [G,H,r,z]
    linear_combination p.v*(hx2)+p.c*hx5
  · simp [growth,hz3,hx2,F,P0]
    ring
  · simp only [growth,Matrix.cons_val_succ,Matrix.cons_val_zero]
    rw [hz3]
    dsimp [U,D,R0,z]
    linear_combination p.j*hx5-(p.q*s p-p.zeta+(p.q*p.e+p.zeta)*x 4)*(hj)

theorem face_rates (p : Parameters) (hp : Positive p) (mask : ℕ) (x : State)
    (hx : FacePhysical p mask x) (h0 : Present mask 0) (h2 : Present mask 2)
    (h5 : Present mask 5) (h3 : ¬Present mask 3) :
    growth p x 1=G p+H p*x 4-x 1 ∧
    growth p x 3= -F p+p.f*x 1+p.g*p.e*x 4 ∧
    -growth p x 4=U p+p.h*x 1+D p*x 4 :=
  rates p hp x (hx.resident 0 h0) (hx.resident 2 h2) (hx.resident 5 h5) (hx.absent 3 h3)

/-- The terminal constraints give the strict source budget directly, without a division. -/
theorem budget (p : Parameters) (hp : Positive p) (v : ReducedMixture p)
    (hGA : 0<v.GA) : F p<p.e*p.g*(1+p.i+p.T) := by
  have ht := ReducedMixture.terminal_facts hp v hGA
  obtain ⟨_,_,_,ha,hr,hz,hT,hN,_,_,_⟩ := parameter_signs p hp
  obtain ⟨hsmall1,hsmall2,_,_,_⟩ := face43_bounds p hp v.fixed43 v.physical43
  have hr1 : p.r<1 := by linarith only [hsmall1,hz]
  have hfr : p.f*p.r+p.g<1 := by nlinarith only [hsmall2,mul_pos hp.f hz]
  have hsmall : 0<p.T*(1-p.r)+p.i*(1-(p.f*p.r+p.g)) := by
    have h1 := mul_pos hT (sub_pos.mpr hr1)
    have h2 := mul_pos hp.i (sub_pos.mpr hfr)
    linarith only [h1,h2]
  have hI := ht.Ihat_pos
  have hav := mul_nonneg ha.le hp.v
  have hnz := mul_pos (mul_pos hN hz) ht.V_pos
  have hVupper : v.V<p.T+p.i := by
    dsimp [ReducedMixture.Ihat] at hI
    dsimp [N] at hI hnz
    nlinarith only [hI,hav,hnz,hsmall]
  obtain ⟨hy,hX,hV,hM,_⟩ := v.terminal_identities
  have hcw : 1<p.c*v.w := by nlinarith only [hM,ht.M_pos,mul_nonneg hp.v ht.X_pos.le]
  have hj : p.c*p.alpha=p.j := by dsimp [alpha]; field_simp [hp.c.ne']
  have hTgap : p.T<p.h+p.j*v.w := by
    have hg := mul_pos ha (sub_pos.mpr hcw)
    dsimp [T]
    rw [← hj]
    nlinarith only [hg]
  have hbalance : (1+p.d*p.g+p.e*p.i*p.g)*v.V=
      (1+p.d*p.g)*(p.h+p.j*v.w)+p.i*p.f := by
    linear_combination (1+p.d*p.g)*hV-p.i*hy-p.i*p.g*hX
  have hd:=hp.d; have hg:=hp.g; have he:=hp.e; have hi:=hp.i
  have hQ : 0<1+p.d*p.g+p.e*p.i*p.g := by positivity
  have hbudget := mul_lt_mul_of_pos_left hVupper hQ
  have hgap := mul_lt_mul_of_pos_left hTgap (by positivity : 0<1+p.d*p.g)
  have hnum : 0<p.i*(p.e*p.g*(1+p.i+p.T)-F p) := by
    dsimp [F,P0,s]
    nlinarith only [hbudget,hgap,hbalance]
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hp.i).mp hnum)

def C0f (p : Parameters) : ℝ := p.f*(1+p.i)+p.T*P0 p+p.alpha*p.v*p.f*s p
def C1f (p : Parameters) : ℝ := p.T*p.g*p.e-p.f+p.alpha*p.v*p.e*p.f

theorem comparison (p : Parameters) (hp : Positive p) (gamma beta beta53 : ℝ)
    (hs : 0<s p) (hb : 0≤beta) (hbound : beta≤beta53)
    (hendpoint : D p*beta53= -U p)
    (hrow : -F p+p.f*gamma+p.g*p.e*beta≤0)
    (hbudget : F p<p.e*p.g*(1+p.i+p.T)) :
    U p+p.h*gamma+D p*beta < p.alpha*(G p+H p*beta-gamma) := by
  obtain ⟨_,_,_,ha,hr,hz,hT,_,_,_,_⟩ := parameter_signs p hp
  obtain ⟨hR,hH,hD⟩ := signs p hp
  have hf:=hp.f; have hi:=hp.i; have hg:=hp.g; have he:=hp.e
  have hh:=hp.h; have hd:=hp.d; have hv:=hp.v
  have hP : 0<P0 p := by dsimp [P0]; positivity
  have hC0 : 0<C0f p := by dsimp [C0f]; positivity
  have hid :
      p.f*(p.alpha*(G p+H p*beta-gamma)-(U p+p.h*gamma+D p*beta))-
        (C0f p+C1f p*beta)=p.T*(F p-p.f*gamma-p.g*p.e*beta) := by
    dsimp [G,H,U,D,C0f,C1f,F,P0,R0,r,z,T]
    ring
  have hnonneg := mul_nonneg hT.le (show 0≤F p-p.f*gamma-p.g*p.e*beta by linarith only [hrow])
  have hlower : C0f p+C1f p*beta≤
      p.f*(p.alpha*(G p+H p*beta-gamma)-(U p+p.h*gamma+D p*beta)) := by
    linarith only [hid,hnonneg]
  have hpositive : 0<C0f p+C1f p*beta := by
    by_cases hC1 : 0≤C1f p
    · exact add_pos_of_pos_of_nonneg hC0 (mul_nonneg hC1 hb)
    · have hC1neg : C1f p<0 := lt_of_not_ge hC1
      have hmono := mul_le_mul_of_nonpos_left hbound hC1neg.le
      have hbudgeth := mul_lt_mul_of_pos_left hbudget hp.h
      have hgap : 0< -p.h*F p+p.T*p.g*p.e*(1+p.i+p.h) := by
        have hpos : 0<p.alpha*p.g*p.e*(1+p.i) := by positivity
        dsimp [T] at hbudgeth ⊢
        nlinarith only [hbudgeth,hpos]
      have hsum : 0<
          p.alpha*p.f*(R0 p*(p.d+p.e*p.i)+p.z*p.i)+
          p.alpha*p.T*(R0 p*p.e+p.z*(1+p.d*p.g))+
          p.alpha*P0 p+(-p.h*F p+p.T*p.g*p.e*(1+p.i+p.h))+
          p.alpha*p.v*p.f*(p.d*(1+p.alpha*p.z)+p.e*(p.h+p.i)) := by
        positivity
      have hend : D p*(C0f p+C1f p*beta53)=
          p.alpha*p.f*(R0 p*(p.d+p.e*p.i)+p.z*p.i)+
          p.alpha*p.T*(R0 p*p.e+p.z*(1+p.d*p.g))+
          p.alpha*P0 p+(-p.h*F p+p.T*p.g*p.e*(1+p.i+p.h))+
          p.alpha*p.v*p.f*(p.d*(1+p.alpha*p.z)+p.e*(p.h+p.i)) := by
        have heq : D p*beta53+U p=0 := by linarith only [hendpoint]
        dsimp [D,C0f,C1f,U,F,P0,s,R0,T,r,z] at heq ⊢
        linear_combination ((p.h+p.alpha)*p.g*p.e-p.f+p.alpha*p.v*p.e*p.f)*heq
      have hendpos : 0<C0f p+C1f p*beta53 :=
        (mul_pos_iff_of_pos_left hD).mp (by rw [hend]; exact hsum)
      linarith only [hendpos,hmono]
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hp.f).mp (lt_of_lt_of_le hpositive hlower))

structure PoolFacts {p : Parameters} (b : FaceBlock p 37 39 53) : Prop where
  mean_rates : growth p b.mean 1=G p+H p*b.mean 4-b.mean 1 ∧
    growth p b.mean 3= -F p+p.f*b.mean 1+p.g*p.e*b.mean 4 ∧
    -growth p b.mean 4=U p+p.h*b.mean 1+D p*b.mean 4
  beta_pos : 0<b.mean 4
  beta_bound : b.mean 4≤b.z 4
  endpoint : D p*b.z 4= -U p
  s_pos : 0<s p
  gain_pos : 0<growth p b.mean 1
  df : p.e<p.d*p.f

theorem pool_facts (p : Parameters) (hp : Positive p) (b : FaceBlock p 37 39 53)
    (h53 : 0<b.weights.u) (hUA : 0< -growth p b.mean 4)
    (hrow : growth p b.mean 3≤0) : PoolFacts b := by
  obtain ⟨_,_,_,ha,hr,hz,hT,_,_,_,_⟩ := parameter_signs p hp
  obtain ⟨hR,hH,hD⟩ := signs p hp
  have hzphys := b.physicalZ h53
  have hb53 := hzphys.positive 4 (by decide)
  have hz1 := hzphys.absent 1 (by decide)
  have hz4 := hzphys.resident 4 (by decide)
  have hzrates := face_rates p hp 53 b.z hzphys (by decide) (by decide) (by decide) (by decide)
  have hend : D p*b.z 4= -U p := by
    have h := hzrates.2.2
    rw [hz1,hz4] at h
    linarith only [h]
  have hU : U p<0 := by nlinarith only [hend,mul_pos hD hb53]
  have hx4 := weighted_eq b.weights.s (b.x 4) 0 b.weights.hs
    (fun h => (b.physicalX h).absent 4 (by decide))
  have hy4 := weighted_eq b.weights.t (b.y 4) 0 b.weights.ht
    (fun h => (b.physicalY h).absent 4 (by decide))
  have hx1 := weighted_eq b.weights.s (b.x 1) 0 b.weights.hs
    (fun h => (b.physicalX h).absent 1 (by decide))
  have hbeta : b.mean 4=b.weights.u*b.z 4 := by
    dsimp [FaceBlock.mean,blend]
    rw [hx4,hy4]
    ring
  have hgamma : b.mean 1=b.weights.t*b.y 1 := by
    dsimp [FaceBlock.mean,blend]
    rw [hx1,hz1]
    ring
  have hu1 : b.weights.u≤1 := by linarith only [b.weights.normalized,b.weights.hs,b.weights.ht]
  have ht1 : b.weights.t≤1 := by linarith only [b.weights.normalized,b.weights.hs,b.weights.hu]
  have hbetapos : 0<b.mean 4 := by rw [hbeta]; exact mul_pos h53 hb53
  have hbetabound : b.mean 4≤b.z 4 := by
    rw [hbeta]
    simpa using mul_le_mul_of_nonneg_right hu1 hb53.le
  have hm := rates p hp b.mean (b.resident 0 (by decide) (by decide) (by decide))
    (b.resident 2 (by decide) (by decide) (by decide))
    (b.resident 5 (by decide) (by decide) (by decide))
    (b.absent 3 (by decide) (by decide) (by decide))
  have hUb : U p+D p*b.mean 4≤0 := by
    have hle := mul_le_mul_of_nonneg_left hbetabound hD.le
    linarith only [hle,hend]
  have hgammapos : 0<b.mean 1 := by
    have hprod : 0<p.h*b.mean 1 := by linarith only [hUA,hm.2.2,hUb]
    exact (mul_pos_iff_of_pos_left hp.h).mp hprod
  have htpos : 0<b.weights.t := by
    by_contra hn
    have ht0 : b.weights.t=0 := le_antisymm (le_of_not_gt hn) b.weights.ht
    rw [ht0,zero_mul] at hgamma
    linarith only [hgamma,hgammapos]
  have hyphys := b.physicalY htpos
  have hyrates := face_rates p hp 39 b.y hyphys (by decide) (by decide) (by decide) (by decide)
  have hy1 : b.y 1=G p := by
    have h := hyrates.1
    rw [hyphys.resident 1 (by decide),hyphys.absent 4 (by decide)] at h
    linarith only [h]
  have hUAid : -growth p b.mean 4=b.weights.s*U p+b.weights.t*(U p+p.h*G p) := by
    rw [hm.2.2,hbeta,hgamma,hy1]
    linear_combination -(U p)*b.weights.normalized+b.weights.u*hend
  have hV39 : 0<U p+p.h*G p := by
    have hn := mul_nonpos_of_nonneg_of_nonpos b.weights.hs hU.le
    have htprod : 0<b.weights.t*(U p+p.h*G p) := by linarith only [hUA,hUAid,hn]
    exact (mul_pos_iff_of_pos_left htpos).mp htprod
  have hs : 0<s p := by
    have hid : U p+p.h*G p=(p.h*p.r+p.alpha*R0 p)*s p-p.T*p.z-1-p.i := by
      dsimp [U,G,T]
      ring
    have hc : 0<p.h*p.r+p.alpha*R0 p := by have hh:=hp.h; positivity
    have htz := mul_pos hT hz
    have hprod : 0<(p.h*p.r+p.alpha*R0 p)*s p := by linarith only [hV39,hid,htz,hp.i]
    exact (mul_pos_iff_of_pos_left hc).mp hprod
  have hG : 0<G p := by rw [← hy1]; exact hyphys.positive 1 (by decide)
  have hGA : 0<growth p b.mean 1 := by
    have hn := mul_nonneg (sub_nonneg.mpr ht1) hG.le
    have hb := mul_pos hH hbetapos
    rw [hm.1,hgamma,hy1]
    nlinarith only [hn,hb]
  have hF : 0<F p := by
    have hg := mul_pos hp.f hgammapos
    have hb := mul_pos (mul_pos hp.g hp.e) hbetapos
    linarith only [hrow,hm.2.1,hg,hb]
  have hf1 : 1<p.f := by
    have hgs := mul_pos hp.g hs
    dsimp [F,P0] at hF
    linarith only [hF,hgs]
  have hdf : p.e<p.d*p.f := by
    have h1 := mul_pos hp.f hs
    have h2 := mul_pos hp.e (sub_pos.mpr hf1)
    dsimp [s] at h1
    nlinarith only [h1,h2]
  exact ⟨hm,hbetapos,hbetabound,hend,hs,hGA,hdf⟩

end Source53

theorem source53_exclusion (p : Parameters) (hp : Positive p) (v : Mixture p 53)
    (h53 : 0<v.source.weights.u) : False := by
  let r := v.reduced (by decide) (by decide) (by decide)
  have hUA := ReducedMixture.source_loss_positive hp r
  have hrow := ReducedMixture.source_row3 r
  have hf := Source53.pool_facts p hp v.source h53 hUA hrow
  have hb := Source53.budget p hp r hf.gain_pos
  have hc := Source53.comparison p hp (v.source.mean 1) (v.source.mean 4) (v.source.z 4)
    hf.s_pos hf.beta_pos.le hf.beta_bound hf.endpoint
    (by rw [← hf.mean_rates.2.1]; exact hrow) hb
  rw [← hf.mean_rates.1,← hf.mean_rates.2.2] at hc
  exact ReducedMixture.reduced_exclusion hp r hf.gain_pos hc hf.df
end
end Maths.SixSpeciesClassification.BulkAveraged4e
