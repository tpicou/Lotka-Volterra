import Maths.SixSpeciesClassification.BulkAveraged4ePhysical
import Maths.SixSpeciesClassification.BulkAveraged4eComparison

namespace Maths.SixSpeciesClassification.BulkAveraged4e
noncomputable section
open Parameters
namespace ReducedMixture

def L0 {p : Parameters} (v : ReducedMixture p) : ℝ := p.q*v.X+p.zeta*v.V+v.w
def Delta {p : Parameters} (v : ReducedMixture p) : ℝ := p.k-(p.t*v.X+p.l*v.V+v.w)
def k0 {p : Parameters} (v : ReducedMixture p) : ℝ := p.t*(1+v.X)+p.l*v.V+v.w
def s0 {p : Parameters} (v : ReducedMixture p) : ℝ := (p.l*p.C-v.k0)/(1+p.l*p.J)
def V0 {p : Parameters} (v : ReducedMixture p) : ℝ := (p.C+p.J*v.k0)/(1+p.l*p.J)
def K0 {p : Parameters} (v : ReducedMixture p) : ℝ :=
  1+p.d*(p.g+p.f*p.v)-p.d*p.c*p.f*v.s0+p.e*v.V0
def I0 {p : Parameters} (v : ReducedMixture p) : ℝ := p.q+v.s0-p.zeta*v.V0
def Kconst {p : Parameters} (v : ReducedMixture p) : ℝ :=
  1+p.d*(p.g+p.f*p.v)+p.e*p.C+(p.d*p.c*p.f+p.e*p.J)*(v.w+p.t*(1+v.X))
def Khat {p : Parameters} (v : ReducedMixture p) : ℝ :=
  (1+v.X)*(p.N+p.d*(p.h+p.alpha)*p.g+p.d*p.alpha*p.f*p.v)+p.d*p.alpha*p.f*v.M
def Iconst {p : Parameters} (v : ReducedMixture p) : ℝ :=
  p.q-v.w-p.zeta*p.C-p.zeta*p.J*v.w-p.t*(1+v.X)*(1+p.zeta*p.J)
def Ihat {p : Parameters} (v : ReducedMixture p) : ℝ :=
  p.N*(p.r-p.z*v.V)+p.i*p.g-p.alpha*p.v-v.V
def Lhat {p : Parameters} (v : ReducedMixture p) : ℝ := p.c*v.L0

theorem terminal_identities {p : Parameters} (v : ReducedMixture p) :
    v.y=p.g*v.X-p.f ∧ v.X= -p.d*v.y+p.e*v.V ∧
    v.V=p.h-p.i*v.y+p.j*v.w ∧ v.M=p.c*v.w-p.v*v.X-1 ∧
    growth p v.terminal 5=p.k*v.terminal 0+p.t*v.X+p.l*v.V+v.w-p.k := by
  have h2 := v.physicalTerminal.resident2
  have h3 := v.physicalTerminal.resident3
  have h4 := v.physicalTerminal.resident4
  have hz := v.physicalTerminal.absent1
  simp [growth,hz] at h2 h3 h4
  dsimp [X,V,y,w,M]
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith only [h3]
  · nlinarith only [h2]
  · nlinarith only [h4]
  · simp [growth,hz]; ring
  · simp [growth]; ring

theorem terminal_positive {p : Parameters} (hp : Positive p) (v : ReducedMixture p)
    (hGA : 0<v.GA) : 0<v.M ∧ 0<v.w ∧ 0<v.V ∧ 0<v.X ∧ p.q<v.w := by
  have hM := terminal_loss_positive hp v hGA
  obtain ⟨hy,hX,hV,hMdef,_⟩ := v.terminal_identities
  have hXone : 0<1+v.X := by dsimp [X]; linarith only [v.physicalTerminal.positive2]
  obtain ⟨_,_,hv,_,hcq⟩ := face43_bounds p hp v.fixed43 v.physical43
  have hVX := mul_nonneg hp.v hXone.le
  have hcw : 0<p.c*v.w := by nlinarith only [hM,hMdef,hVX,hv]
  have hw : 0<v.w := (mul_pos_iff_of_pos_left hp.c).mp hcw
  have hQ : 0<1+p.d*p.g+p.e*p.i*p.g := by
    have hd:=hp.d; have hg:=hp.g; have he:=hp.e; have hi:=hp.i
    positivity
  have hbalance : (1+p.d*p.g+p.e*p.i*p.g)*v.V=
      (1+p.d*p.g)*(p.h+p.j*v.w)+p.i*p.f := by
    linear_combination (1+p.d*p.g)*hV-p.i*hy-p.i*p.g*hX
  have hVpos : 0<v.V := by
    have hd:=hp.d; have hg:=hp.g; have hh:=hp.h; have hj:=hp.j; have hi:=hp.i; have hf:=hp.f
    have hpv : 0<(1+p.d*p.g+p.e*p.i*p.g)*v.V := by rw [hbalance]; positivity
    exact (mul_pos_iff_of_pos_left hQ).mp hpv
  have hbalanceX : (1+p.d*p.g)*v.X=p.d*p.f+p.e*v.V := by
    linear_combination hX-p.d*hy
  have hXpos : 0<v.X := by
    have hd:=hp.d; have hg:=hp.g; have he:=hp.e; have hf:=hp.f
    have hpx : 0<(1+p.d*p.g)*v.X := by rw [hbalanceX]; positivity
    exact (mul_pos_iff_of_pos_left (by positivity : 0<1+p.d*p.g)).mp hpx
  have hbound : p.c*p.q<p.c*v.w := by
    have hvx := mul_nonneg hp.v hXpos.le
    nlinarith only [hM,hMdef,hvx,hcq]
  exact ⟨hM,hw,hVpos,hXpos,(mul_lt_mul_iff_of_pos_left hp.c).mp hbound⟩

theorem retained_terminal_row5 {p : Parameters} (hp : Positive p) (v : ReducedMixture p)
    (hGA : 0<v.GA) : 0<v.L0 ∧ 0≤v.Delta ∧ v.L0≤v.L ∧ 0<v.I := by
  obtain ⟨_,hw,hV,hX,_⟩ := terminal_positive hp v hGA
  obtain ⟨hD,hq,hzeta,_,_,_,_,_,_,_,_⟩ := parameter_signs p hp
  have hL0 : 0<v.L0 := by dsimp [L0]; positivity
  have h5 := v.terminal_row5
  have hid := v.terminal_identities.2.2.2.2
  have hDelt : 0≤v.Delta := by
    have hn := mul_nonneg hp.k.le v.physicalTerminal.nonneg0
    dsimp [Delta]
    nlinarith only [hid,h5,hn]
  have h05 := normalized_row05 p hp v.terminal
  have hLbound : v.L0≤v.L := by
    have hd := div_nonpos_of_nonpos_of_nonneg h5 hD.le
    dsimp [L0,X,V,w,L]
    nlinarith only [h05,hd]
  have hLpos := lt_of_lt_of_le hL0 hLbound
  have hrow := (rate_rows hp v).2.2.1
  have hIprod : 0<v.dm*v.I := lt_of_lt_of_le (mul_pos v.hcm hLpos) hrow
  exact ⟨hL0,hDelt,hLbound,(mul_pos_iff_of_pos_left v.hdm).mp hIprod⟩

theorem fixed58_comparison {p : Parameters} (hp : Positive p) (v : ReducedMixture p) :
    v.K-v.K0=(p.d*p.c*p.f+p.e*p.J)*v.Delta/(1+p.l*p.J) ∧
    v.I0-v.I=(1+p.zeta*p.J)*v.Delta/(1+p.l*p.J) := by
  obtain ⟨_,_,_,_,_,_,_,_,hJ,_,_⟩ := parameter_signs p hp
  have hl := hp.l
  have hden : 0<1+p.l*p.J := by positivity
  obtain ⟨_,_,hV,hs⟩ := face58_coordinates p hp v.fixed58 v.physical58
  obtain ⟨hK,hI⟩ := face58_rates p hp v.fixed58 v.physical58
  have hs0 : v.fixed58 5-1=v.s0-v.Delta/(1+p.l*p.J) := by
    dsimp [s0]
    rw [← sub_div]
    apply (eq_div_iff hden.ne').2
    dsimp [Delta,k0]
    nlinarith only [hs]
  have hV0 : v.fixed58 4-1=v.V0+p.J*v.Delta/(1+p.l*p.J) := by
    rw [hV,hs0]
    dsimp [s0,V0]
    field_simp [hden.ne']
    ring
  dsimp [K,I]
  rw [hK,hI,hs0,hV0]
  constructor <;> dsimp [K0,I0] <;> ring

theorem affine_identities {p : Parameters} (hp : Positive p) (v : ReducedMixture p) :
    (1+p.l*p.J)*v.K0=v.Kconst+p.l*p.c*v.Khat ∧
    (1+p.l*p.J)*v.I0=v.Iconst+p.l*v.Ihat ∧
    v.B0-v.Ihat=(1+v.V)*(1+p.N*p.z) ∧
    v.Lhat=p.r*v.X+p.z*v.V+1+v.M := by
  obtain ⟨hy,hX,hV,hM,_⟩ := v.terminal_identities
  obtain ⟨_,_,_,_,_,_,_,_,hJ,_,_⟩ := parameter_signs p hp
  have hl := hp.l
  have hden : 0<1+p.l*p.J := by positivity
  have hj : p.c*p.alpha=p.j := by dsimp [alpha]; field_simp [hp.c.ne']
  have hXB : (1+p.d*p.g)*v.X=p.d*p.f+p.e*v.V := by
    linear_combination hX-p.d*hy
  have hV' : v.V=p.h+p.i*p.f+p.c*p.alpha*v.w-p.i*p.g*v.X := by
    linear_combination hV-p.i*hy-v.w*hj
  have hnum : (1+p.l*p.J)*v.K0=
      (1+p.l*p.J)*(1+p.d*(p.g+p.f*p.v))-p.d*p.c*p.f*(p.l*p.C-v.k0)+
        p.e*(p.C+p.J*v.k0) := by
    dsimp [K0,s0,V0]
    field_simp [hden.ne']
  refine ⟨?_,?_,?_,?_⟩
  · rw [hnum]
    dsimp [Kconst,Khat,k0]
    rw [hM]
    dsimp [J,N,T,C]
    linear_combination -p.l*p.c*(p.h+p.alpha+p.i*p.f)*hXB+p.l*p.c*p.d*p.f*hV'
  · dsimp [I0,s0,V0,Iconst,Ihat,k0]
    field_simp [hden.ne']
    dsimp [J,N,T,C,r,z]
    ring
  · dsimp [B0]
    rw [face43_growth4 p hp v.fixed43 v.physical43]
    dsimp [Ihat,J,N,T,C,R,r,z]
    ring
  · dsimp [Lhat,L0,r,z]
    linear_combination -hM

structure TerminalFacts {p : Parameters} (v : ReducedMixture p) : Prop where
  M_pos : 0<v.M
  X_pos : 0<v.X
  V_pos : 0<v.V
  w_gt_q : p.q<v.w
  B0_pos : 0<v.B0
  L0_pos : 0<v.L0
  K0_pos : 0<v.K0
  I_pos : 0<v.I
  E_pos : 0<v.E
  E_lt_e : v.E<p.e
  Kconst_pos : 0<v.Kconst
  Iconst_neg : v.Iconst<0
  Khat_lower : p.d*p.alpha*p.f*v.M<v.Khat
  Lhat_gt_one : 1<v.Lhat
  Ihat_pos : 0<v.Ihat
  B0_gt_Ihat : v.Ihat<v.B0
  K_bound : v.K0≤v.K
  I_bound : v.I≤v.I0
  L_bound : v.L0≤v.L

theorem terminal_facts {p : Parameters} (hp : Positive p) (v : ReducedMixture p)
    (hGA : 0<v.GA) : TerminalFacts v := by
  obtain ⟨hD,hq,hzeta,halpha,hr,hz,hT,hN,hJ,hC,hR⟩ := parameter_signs p hp
  have hd:=hp.d; have hc:=hp.c; have hf:=hp.f; have hg:=hp.g; have hh:=hp.h
  have he:=hp.e; have hi:=hp.i; have hl:=hp.l; have hv:=hp.v; have ht:=hp.t
  obtain ⟨hM,hw,hV,hX,hqw⟩ := terminal_positive hp v hGA
  obtain ⟨hL0,hDelta,hL,hI⟩ := retained_terminal_row5 hp v hGA
  obtain ⟨hKdiff,hIdiff⟩ := fixed58_comparison hp v
  obtain ⟨hKid,hIid,hBid,hLid⟩ := affine_identities hp v
  have hden : 0<1+p.l*p.J := by positivity
  have hKC : 0<v.Kconst := by dsimp [Kconst]; positivity
  have hIC : v.Iconst<0 := by
    have hpos : 0<v.w-p.q+p.zeta*p.C+p.zeta*p.J*v.w+
        p.t*(1+v.X)*(1+p.zeta*p.J) := by
      have hdifference := sub_pos.mpr hqw
      positivity
    dsimp [Iconst]
    nlinarith only [hpos]
  have hKh : p.d*p.alpha*p.f*v.M<v.Khat := by
    have hpos : 0<(1+v.X)*(p.N+p.d*(p.h+p.alpha)*p.g+p.d*p.alpha*p.f*p.v) := by positivity
    dsimp [Khat]
    linarith only [hpos]
  have hKhat : 0<v.Khat := lt_trans (by positivity) hKh
  have hK0 : 0<v.K0 := by
    have hprod : 0<(1+p.l*p.J)*v.K0 := by rw [hKid]; positivity
    exact (mul_pos_iff_of_pos_left hden).mp hprod
  have hKbound : v.K0≤v.K := by
    have hnonneg : 0≤(p.d*p.c*p.f+p.e*p.J)*v.Delta/(1+p.l*p.J) := by positivity
    linarith only [hKdiff,hnonneg]
  have hIbound : v.I≤v.I0 := by
    have hnonneg : 0≤(1+p.zeta*p.J)*v.Delta/(1+p.l*p.J) := by positivity
    linarith only [hIdiff,hnonneg]
  have hI0 : 0<v.I0 := lt_of_lt_of_le hI hIbound
  have hIhat : 0<v.Ihat := by
    have hprod := mul_pos hden hI0
    have hlprod : 0<p.l*v.Ihat := by linarith only [hIid,hprod,hIC]
    exact (mul_pos_iff_of_pos_left hl).mp hlprod
  have hBcomp : v.Ihat<v.B0 := by
    have hgap : 0<(1+v.V)*(1+p.N*p.z) := by positivity
    linarith only [hBid,hgap]
  have hB0 : 0<v.B0 := lt_trans hIhat hBcomp
  have hLhat : 1<v.Lhat := by
    have hpos : 0<p.r*v.X+p.z*v.V+v.M := by positivity
    linarith only [hLid,hpos]
  have hE : 0<v.E := by
    have hK := lt_of_lt_of_le hK0 hKbound
    have hrow := (rate_rows hp v).2.1
    have hprod : 0<v.bm*v.E := lt_of_lt_of_le (mul_pos v.hdm hK) hrow
    exact (mul_pos_iff_of_pos_left v.hbm).mp hprod
  have hEbound : v.E<p.e := by
    obtain ⟨_,_,h3⟩ := face43_coordinates p hp v.fixed43 v.physical43
    have hz2 := v.physical43.absent 2 (by decide)
    have hz4 := v.physical43.absent 4 (by decide)
    have hpos : 0<1+p.d*(p.g+p.f*(p.r+p.z)) := by positivity
    dsimp [E]
    simp [growth,hz2,hz4,h3]
    nlinarith only [hpos]
  exact ⟨hM,hX,hV,hqw,hB0,hL0,hK0,hI,hE,hEbound,hKC,hIC,hKh,hLhat,hIhat,hBcomp,hKbound,hIbound,hL⟩

theorem reduced_exclusion {p : Parameters} (hp : Positive p) (v : ReducedMixture p)
    (hGA : 0<v.GA) (hsource : v.UA<p.alpha*v.GA) (hdf : p.e<p.d*p.f) : False := by
  have h := terminal_facts hp v hGA
  have hUA := source_loss_positive hp v
  obtain ⟨_,_,_,halpha,_,_,_,_,hJ,_,_⟩ := parameter_signs p hp
  have hcoeff := BulkAveraged4eComparison.coefficient_gap p.alpha v.GA v.B0 v.UA v.E v.Ihat
    v.M v.Khat v.Lhat p.d p.f halpha hGA h.B0_pos hUA h.E_pos h.Ihat_pos h.M_pos
    hsource h.B0_gt_Ihat (lt_trans h.E_lt_e hdf) h.Khat_lower h.Lhat_gt_one
  obtain ⟨hKid,hIid,_,_⟩ := affine_identities hp v
  have hl := hp.l
  have hgap := BulkAveraged4eComparison.affine_gap v.GA v.B0 v.UA v.E v.M v.K0 v.L0 v.I0
    v.Kconst v.Iconst v.Khat v.Lhat v.Ihat p.c p.l p.J hGA h.B0_pos hUA h.E_pos h.M_pos
    h.L0_pos h.Kconst_pos h.Iconst_neg hl.le (by positivity) hcoeff hKid hIid rfl
  have hactual := BulkAveraged4eComparison.actual_gap v.GA v.B0 v.UA v.E v.M v.K0 v.L0 v.I0
    v.K v.L v.I hGA h.B0_pos hUA h.E_pos h.M_pos h.K0_pos h.L0_pos h.K_bound h.L_bound h.I_bound hgap
  obtain ⟨h4,h2,h0,h1⟩ := rate_rows hp v
  have hbound := BulkAveraged4eComparison.four_rows_bound v.GA v.B0 v.K v.L v.UA v.E v.I v.M
    v.am v.bm v.dm v.cm hGA h.B0_pos (lt_of_lt_of_le h.K0_pos h.K_bound)
    (lt_of_lt_of_le h.L0_pos h.L_bound) hUA h.E_pos h.I_pos h.M_pos
    v.ham v.hbm v.hdm v.hcm h4 h2 h0 h1
  exact (not_lt_of_ge hbound) hactual

end ReducedMixture
end
end Maths.SixSpeciesClassification.BulkAveraged4e
