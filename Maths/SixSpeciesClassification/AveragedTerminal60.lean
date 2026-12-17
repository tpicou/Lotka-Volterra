import Maths.SixSpeciesClassification.AveragedPopulationExclusion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push

/-! Extension of the compensated pairs to terminals containing face60.

The population difference is W57 - Wterminal, not W57. The face60 identities
prove this difference positive. The weighted theorem allows zero-weight
alternatives without their resident assumptions. The new positive remainder
also proves the second product for the terminal44/46/60 group. Actual matrix
extraction and exhaustive scanner coverage remain separate.
No class verdict or permanence theorem is asserted here. -/
namespace Maths.SixSpeciesClassification.AveragedTerminal60

open AveragedPopulationExclusion

/-- The literal face57 and60 equations imply two strictly positive population
differences, including when optional coefficients vanish. -/
theorem face60_differences (a b g h j k m K z y W V : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hj : 0 < j)
    (hk : 0 < k) (hK : 0 < K)
    (hz : (K+h*k)*z=g+h*(j*(a+b)+m))
    (hy : (K+h*k)*y=g+h*(m-j))
    (hW : W=1+j*(a+b)+m-k*z)
    (hV : V=1-j+m-k*y) :
    (K+h*k)*(z-y)=h*j*(1+a+b) ∧
    (K+h*k)*(W-V)=K*j*(1+a+b) ∧ 0 < z-y ∧ 0 < W-V := by
  have hd : (K+h*k)*(z-y)=h*j*(1+a+b) := by
    nlinarith only [hz, hy]
  have hw : (K+h*k)*(W-V)=K*j*(1+a+b) := by
    calc
      (K+h*k)*(W-V) = (K+h*k)*j*(1+a+b)-k*((K+h*k)*(z-y)) := by
        rw [hW, hV]
        ring
      _ = K*j*(1+a+b) := by rw [hd]; ring
  have hden : 0 < K+h*k := by positivity
  have hdiff : 0 < z-y := (mul_pos_iff_of_pos_left hden).mp (by rw [hd]; positivity)
  have hwpos : 0 < W-V := (mul_pos_iff_of_pos_left hden).mp (by rw [hw]; positivity)
  exact ⟨hd, hw, hdiff, hwpos⟩

/-- The actual face46 numerator gives x1 < 1 without a sign assumption on
its shifted species3 population. All other terminal alternatives have x1=0. -/
theorem face46_coordinate_lt_one (c e g h K v dp C1 : ℝ)
    (hc : 0 < c) (he : 0 < e) (hg : 0 < g) (hh : 0 < h)
    (hK : 0 < K) (hv : 0 < v) (hdp : 0 < dp)
    (hrow : (K+g*(c*v+dp))*(1-C1)=h*(c*v+dp)+K*c*e) : C1 < 1 := by
  have hden : 0 < K+g*(c*v+dp) := by positivity
  have hpos : 0 < 1-C1 := (mul_pos_iff_of_pos_left hden).mp (by rw [hrow]; positivity)
  linarith only [hpos]

/-- Positive occupied components give a strictly positive normalized mean.
No sign is required on a zero-weight component. -/
theorem occupied_mean_pos {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (hw : ∀ t, 0 ≤ w t) (hsum : ∑ t, w t=1)
    (hx : ∀ t, 0 < w t → 0 < x t) : 0 < ∑ t, w t*x t := by
  classical
  have hn : ∀ t, 0 ≤ w t*x t := by
    intro t
    rcases (hw t).eq_or_lt with hzero | hpos
    · rw [← hzero]; simp
    · exact (mul_pos hpos (hx t hpos)).le
  have hex : ∃ t, 0 < w t := by
    by_contra h
    push Not at h
    have hh : (∑ t, w t) ≤ 0 := Finset.sum_nonpos (fun t _ => h t)
    linarith only [hh, hsum]
  obtain ⟨t, ht⟩ := hex
  exact Finset.sum_pos' (fun t _ => hn t)
    ⟨t, Finset.mem_univ _, mul_pos ht (hx t ht)⟩

/-- A strict upper bound on occupied components survives normalized averaging. -/
theorem occupied_mean_lt {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (bound : ℝ) (hw : ∀ t, 0 ≤ w t)
    (hsum : ∑ t, w t=1) (hx : ∀ t, 0 < w t → x t < bound) :
    (∑ t, w t*x t) < bound := by
  have hp := occupied_mean_pos w (fun t => bound-x t) hw hsum
    (fun t ht => sub_pos.mpr (hx t ht))
  have hid : (∑ t, w t*(bound-x t)) = bound-∑ t, w t*x t := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hid] at hp
  exact sub_pos.mp hp

/-- Scalar data of a terminal compared with face57. In particular W is the
population difference; face60_differences supplies it for the added face. -/
structure Terminal where
  (X W C1 delta diff VC : ℝ)

def Terminal.Valid (_a e j v k m K g h GD : ℝ) (t : Terminal) : Prop :=
  0 < t.X ∧ 0 < t.W ∧ 0 ≤ t.C1 ∧ t.C1 < 1 ∧
  K*t.delta=g*t.C1+h*t.W ∧
  GD=t.X+e*t.diff+v*t.delta ∧
  t.VC=j*t.diff+m*t.C1-k*t.delta-t.W

/-- The strengthened terminal comparison includes any finite normalized
mixture of valid alternatives, with physicality required only when occupied. -/
theorem terminal_mixture_compensation {ι : Type*} [Fintype ι]
    (a e j v k m K g h GD : ℝ) (t : ι → Terminal) (w : ι → ℝ)
    (ha : 0 < a) (he : 0 < e) (hj : 0 < j) (hv : 0 < v)
    (hk : 0 < k) (hm : 0 ≤ m) (hK : 0 < K) (hg : 0 < g)
    (hh : 0 < h) (hGD : a*e < GD)
    (hw : ∀ q, 0 ≤ w q) (hsum : ∑ q, w q=1)
    (hvalid : ∀ q, 0 < w q → (t q).Valid a e j v k m K g h GD) :
    a*e*(∑ q, w q*(t q).VC) < (a*j+m)*GD := by
  have hlocal : ∀ q, 0 < w q → a*e*(t q).VC < (a*j+m)*GD := by
    intro q hq
    obtain ⟨hX,hW,hC,hC1,hbalance,hgd,hvc⟩ := hvalid q hq
    exact (terminal_compensation a e j v k m K g h (t q).X (t q).W
      (t q).C1 (t q).delta (t q).diff GD (t q).VC
      ha he hj hv hk hm hK hg hh hX hW hC hC1 hGD hbalance hgd hvc).2
  have hmixed := occupied_mean_lt w (fun q => a*e*(t q).VC) ((a*j+m)*GD) hw hsum hlocal
  calc
    a*e*(∑ q, w q*(t q).VC) = ∑ q, w q*(a*e*(t q).VC) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ < (a*j+m)*GD := hmixed

/-- Full first-product composition from the source resident identities and
the occupied terminal differences. No sign of the averaged terminal loss is
assumed. The second pair product is deliberately not asserted. -/
theorem source_terminal_first_product {ι : Type*} [Fintype ι]
    (a e h j g k m n P XA delta u EB GA g3 v K GD : ℝ)
    (t : ι → Terminal) (w : ι → ℝ)
    (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (hj : 0 < j)
    (hg : 0 < g) (hk : 0 < k) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hP : 0 < P) (hX : 0 < XA) (hd : 0 < delta)
    (hEB : 0 < EB) (hg3 : g3 ≤ 0) (hv : 0 < v) (hK : 0 < K)
    (hGD : a*e < GD)
    (hresident : EB=e*a*u-P*XA-n*delta)
    (hrows : e*h*GA+e*g3-j*h*EB =
      j*h*XA+(e*(h*k+1)+j*h*n)*delta+e*g*u+e*h*m*u)
    (hw : ∀ q, 0 ≤ w q) (hsum : ∑ q, w q=1)
    (hvalid : ∀ q, 0 < w q → (t q).Valid a e j v k m K g h GD) :
    EB*(∑ q, w q*(t q).VC) < GA*GD := by
  have hsource := source_compensation a e h j g k m n P XA delta u EB GA g3
    ha he hh hj hg hk hm hn hP hX hd hEB hg3 hresident hrows
  have hterminal := terminal_mixture_compensation a e j v k m K g h GD t w
    ha he hj hv hk hm hK hg hh hGD hw hsum hvalid
  have hGDpos : 0 < GD := lt_trans (mul_pos ha he) hGD
  have h1 := mul_lt_mul_of_pos_right hsource.2.2 hGDpos
  have h2 := mul_lt_mul_of_pos_left hterminal hEB
  have hscaled : (a*e)*(EB*(∑ q, w q*(t q).VC)) < (a*e)*(GA*GD) := by
    nlinarith only [h1,h2]
  exact (mul_lt_mul_iff_of_pos_left (mul_pos ha he)).mp hscaled

/-- Physical face27 and a positive species2 loss imply e+f>1. This previously
unused consequence is essential in the added terminal60 sector. -/
theorem source_loss_forces_ef (e f n Y B0 EB : ℝ)
    (he : 0 < e) (hn : 0 ≤ n) (hY : 0 < Y) (hB : 0 < B0)
    (hEB : 0 < EB) (hrow : EB=f-1-e*(B0-1)-n*Y) : 1 < e+f := by
  have hep := mul_pos he hB
  have hnp := mul_nonneg hn hY.le
  nlinarith only [hrow, hEB, hep, hnp]

/-- The strengthened face46 deficit comparison. Unlike the earlier argument,
this includes R>c*e. The positive remainder uses e+f>1 and c>1, obtained
from the actual positive loss rates at faces27 and57. -/
theorem face46_deficit_gt_source (c e f d n p l i g h K q R T : ℝ)
    (hc : 1 < c) (hef : 1 < e+f) (hR : R < 1)
    (hd : 0 < d) (hf : 0 < f) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hl : 0 < l) (hi : 0 < i) (hg : 0 < g) (hT : 0 < T)
    (hlT : 1 < l*T) (hsource : i+T ≤ h-g*R)
    (hK : K=1+i*l)
    (hrow : (K+g*(c*(n+f*l)+d+p*l))*q=
      h*(c*(n+f*l)+d+p*l)+K*c*e) : R < q := by
  let H := c*(n+f*l)+d+p*l
  let E := c*(e+f)+p-R
  have hcpos : 0 < c := by linarith only [hc]
  have hcf : 1 < c*(e+f) := by
    have ht := mul_lt_mul_of_pos_left hef hcpos
    nlinarith only [ht,hc]
  have hE : 0 < E := by dsimp [E]; linarith only [hcf,hp,hR]
  have hH : 0 < H := by dsimp [H]; positivity
  have hleft : 0 ≤ h-g*R-i-T := by linarith only [hsource]
  have hlt : 0 < l*T-1 := by linarith only [hlT]
  have hpositive : 0 < (h-g*R-i-T)*H+i*(c*n+d+l*E)+
      T*(c*n+d)+(l*T-1)*(c*f+p)+E := by positivity
  have hid : (K+g*H)*(q-R) = (h-g*R-i-T)*H+i*(c*n+d+l*E)+
      T*(c*n+d)+(l*T-1)*(c*f+p)+E := by
    have hrow' : (K+g*H)*q=h*H+K*c*e := hrow
    calc
      (K+g*H)*(q-R) = h*H+K*c*e-(K+g*H)*R := by
        rw [mul_sub, hrow']
      _ = _ := by rw [hK]; dsimp [H,E]; ring
  have hKpos : 0 < K := by rw [hK]; positivity
  have hden : 0 < K+g*H := by positivity
  have hgap : 0 < q-R := (mul_pos_iff_of_pos_left hden).mp (by rw [hid]; exact hpositive)
  exact sub_pos.mp hgap

/-- With x0=0 on terminals44/46/60, the actual row0 inequality yields positive
shifted species3 abundance and positive species1 growth before using ID>0. -/
theorem zero_source_terminal_gain_positive (a b c e v dp q y GC g0 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hv : 0 < v) (hdp : 0 < dp) (hq : 0 < q) (hg0 : g0 ≤ 0)
    (hrow0 : g0=1+b*e+a*q-b*v*y)
    (hrow1 : b*GC+c*g0=(b+a*c)*q+c+b*dp*y) : 0 < y ∧ 0 < GC := by
  have hinter : 0 < 1+b*e+a*q := by positivity
  have hyprod : 0 < (b*v)*y := by nlinarith only [hinter,hg0,hrow0]
  have hy : 0 < y := (mul_pos_iff_of_pos_left (mul_pos hb hv)).mp hyprod
  have hrpos : 0 < (b+a*c)*q+c+b*dp*y := by positivity
  have hcg0 : c*g0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hg0
  have hgprod : 0 < b*GC := by linarith only [hrpos,hcg0,hrow1]
  exact ⟨hy,(mul_pos_iff_of_pos_left hb).mp hgprod⟩

/-- Once each occupied terminal deficit exceeds R, the old second-comparison
argument needs no absent-species4 condition and admits terminal60. -/
theorem terminal_gain_from_deficit (a b c P D0 q y R d T dp GC g0 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hP : 0 < P)
    (hy : 0 < y) (hR : 0 < R) (hdp : 0 < dp)
    (hq : R < q) (hg0 : g0 ≤ 0)
    (hsource : d*P*T < D0*R)
    (hrow : b*GC+c*g0=(b+a*c)*q+c+b*dp*y)
    (hcoef : (b+a*c)*P=b*D0+a*c) : d*T < GC := by
  have hcg0 : c*g0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hg0
  have hinc : 0 < c+b*dp*y := by positivity
  have hqscaled := mul_lt_mul_of_pos_left hq (show 0 < b+a*c by positivity)
  have hGC : (b+a*c)*R < b*GC := by nlinarith only [hrow,hcg0,hinc,hqscaled]
  have hGCscaled := mul_lt_mul_of_pos_left hGC hP
  have hcoefR := congrArg (fun x : ℝ => x*R) hcoef
  have hpositive : 0 < a*c*R := by positivity
  have hsourceB := mul_lt_mul_of_pos_left hsource hb
  have hscaled : (P*b)*(d*T) < (P*b)*GC := by
    nlinarith only [hGCscaled,hcoefR,hpositive,hsourceB]
  exact (mul_lt_mul_iff_of_pos_left (mul_pos hP hb)).mp hscaled

/-- Positive occupied deficits above R remain above R after averaging. -/
theorem occupied_mean_gt {ι : Type*} [Fintype ι]
    (w x : ι → ℝ) (R : ℝ) (hw : ∀ t, 0 ≤ w t) (hsum : ∑ t, w t=1)
    (hx : ∀ t, 0 < w t → R < x t) : R < ∑ t, w t*x t := by
  have hp := occupied_mean_pos w (fun t => x t-R) hw hsum
    (fun t ht => sub_pos.mpr (hx t ht))
  have hid : (∑ t, w t*(x t-R)) = (∑ t, w t*x t)-R := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hid] at hp
  exact sub_pos.mp hp

/-- Explicit resident data for the extra60 second-product composition. The
terminal label condition means the deficits for faces44/60 are one and the
deficit for46 is q46. Extraction of these data from matrices is separate. -/
structure SecondProductData where
  (a b c d e f g h i l n p P D0 K v dp Y z T R B0 EB : ℝ)
  (q46 q y GC g0 GB UA ID gamma omega : ℝ)
  (weight deficit : Fin 3 → ℝ)
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  hf : 0 < f
  hg : 0 < g
  hh : 0 < h
  hi : 0 < i
  hl : 0 < l
  hn : 0 ≤ n
  hp : 0 ≤ p
  hY : 0 < Y
  hz : 0 < z
  hT : 0 < T
  hR : 0 < R
  hR1 : R < 1
  hB0 : 0 < B0
  hEB : 0 < EB
  hUA : 0 < UA
  hgamma : 0 < gamma
  homega : 0 < omega
  hPdef : P=1+b*e
  hDdef : D0=P+a*c*e
  hKdef : K=1+i*l
  hvdef : v=n+f*l
  hdpdef : dp=d+p*l
  hsource : d*P*T < D0*R
  hsourceH : i+T ≤ h-g*R
  hUAdef : UA=l*T-1
  hEBdef : EB=f-1-e*(B0-1)-n*Y
  hq46 : (K+g*(c*v+dp))*q46=h*(c*v+dp)+K*c*e
  hweight : ∀ t, 0 ≤ weight t
  hweightSum : ∑ t, weight t=1
  hlabels : ∀ t, 0 < weight t → deficit t=1 ∨ deficit t=q46
  hqdef : q=∑ t, weight t*deficit t
  hg0 : g0 ≤ 0
  hrow0 : g0=1+b*e+a*q-b*v*y
  hrow1 : b*GC+c*g0=(b+a*c)*q+c+b*dp*y
  hsaturated1 : GC*gamma ≤ ID*omega
  hIDdef : ID=c-1-dp*z
  hface27 : 0 < 1-c-p+d*Y
  hsecondBalance : T*GB-UA*Y=T+Y

/-- The complete second-product argument for the terminal44/46/60 group,
including the formerly untreated R>c*e branch. Its input has no GC>d*T or
q46>R assumption. Positivity of ID and c>1 are derived from the saturated row. -/
theorem extra60_second_product (s : SecondProductData) :
    0 < s.GC ∧ 0 < s.ID ∧ s.R < s.q46 ∧ s.d*s.T < s.GC ∧
    s.UA*s.ID < s.GB*s.GC := by
  have ha := s.ha
  have hb := s.hb
  have hc := s.hc
  have he := s.he
  have hg := s.hg
  have hh := s.hh
  have hi := s.hi
  have hl := s.hl
  have hP : 0 < s.P := by rw [s.hPdef]; positivity
  have hK : 0 < s.K := by rw [s.hKdef]; positivity
  have hv : 0 < s.v := by rw [s.hvdef]; exact add_pos_of_nonneg_of_pos s.hn (mul_pos s.hf s.hl)
  have hdp : 0 < s.dp := by rw [s.hdpdef]; exact add_pos_of_pos_of_nonneg s.hd (mul_nonneg s.hp s.hl.le)
  have hq46pos : 0 < s.q46 :=
    (mul_pos_iff_of_pos_left (show 0 < s.K+s.g*(s.c*s.v+s.dp) by positivity)).mp
      (by rw [s.hq46]; positivity)
  have hq : 0 < s.q := by
    rw [s.hqdef]
    apply occupied_mean_pos s.weight s.deficit s.hweight s.hweightSum
    intro t ht
    rcases s.hlabels t ht with hlabel | hlabel
    · rw [hlabel]; norm_num
    · rw [hlabel]; exact hq46pos
  obtain ⟨hy,hGC⟩ := zero_source_terminal_gain_positive
    s.a s.b s.c s.e s.v s.dp s.q s.y s.GC s.g0
    s.ha s.hb s.hc s.he hv hdp hq s.hg0 s.hrow0 s.hrow1
  have hID := loss_positive s.GC s.ID s.gamma s.omega hGC s.hgamma s.homega s.hsaturated1
  have hcz : 0 < s.dp*s.z := mul_pos hdp s.hz
  have hc1 : 1 < s.c := by nlinarith only [hID,s.hIDdef,hcz]
  have hef := source_loss_forces_ef s.e s.f s.n s.Y s.B0 s.EB
    s.he s.hn s.hY s.hB0 s.hEB s.hEBdef
  have hlT : 1 < s.l*s.T := by linarith only [s.hUA,s.hUAdef]
  have hq46 := face46_deficit_gt_source s.c s.e s.f s.d s.n s.p s.l s.i
    s.g s.h s.K s.q46 s.R s.T hc1 hef s.hR1 s.hd s.hf s.hn s.hp
    s.hl s.hi s.hg s.hT hlT s.hsourceH s.hKdef
    (by simpa only [s.hvdef,s.hdpdef,add_assoc] using s.hq46)
  have hqR : s.R < s.q := by
    rw [s.hqdef]
    apply occupied_mean_gt s.weight s.deficit s.R s.hweight s.hweightSum
    intro t ht
    rcases s.hlabels t ht with hlabel | hlabel
    · rw [hlabel]; exact s.hR1
    · rw [hlabel]; exact hq46
  have hcoef : (s.b+s.a*s.c)*s.P=s.b*s.D0+s.a*s.c := by
    rw [s.hDdef,s.hPdef]; ring
  have hgain := terminal_gain_from_deficit s.a s.b s.c s.P s.D0 s.q s.y s.R
    s.d s.T s.dp s.GC s.g0 s.ha s.hb s.hc hP hy s.hR hdp hqR
    s.hg0 s.hsource s.hrow1 hcoef
  have hpair := second_pair s.d s.T s.Y s.c s.p s.z s.dp s.GB s.GC s.UA s.ID
    s.hd s.hT s.hY s.hp s.hz hdp s.hUA hgain s.hface27 s.hIDdef s.hsecondBalance
  exact ⟨hGC,hID,hq46,hgain,hpair⟩

end Maths.SixSpeciesClassification.AveragedTerminal60
