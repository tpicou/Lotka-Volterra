import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sign deductions and saturated-mixture exclusion for the averaged-population
proof. The hypotheses are explicit resident identities and physical population
bounds. Their extraction from the literal matrices and the finite list of
community families is still verified separately. No permanence theorem is
asserted by this module. Optional coefficients are allowed to be zero. -/
namespace Maths.SixSpeciesClassification.AveragedPopulationExclusion

/-- A positive entry in one block forces the opposite block's loss positive. -/
theorem loss_positive (gain loss mass other : ℝ)
    (hg : 0 < gain) (hm : 0 < mass) (ho : 0 < other)
    (hrow : gain * mass ≤ loss * other) : 0 < loss := by
  have hp : 0 < loss * other := lt_of_lt_of_le (mul_pos hg hm) hrow
  exact (mul_pos_iff_of_pos_right ho).mp hp

/-- Source residency and the actual row3 residual give the three bounds needed
by both terminal alternatives. In particular no sign of R is postulated. -/
theorem source_bounds (d P c n f p D0 l T R x1 h V g i g3 UA : ℝ)
    (hd : 0 < d) (hP : 0 < P) (hc : 0 < c) (hn : 0 ≤ n)
    (hf : 0 < f) (hp : 0 ≤ p) (hD : 0 < D0) (hl : 0 < l)
    (hx1 : 0 < x1) (hh : 0 < h) (hV : 0 ≤ V) (hi : 0 < i)
    (hg3 : g3 ≤ 0) (hUA : 0 < UA) (hua : UA=l*T-1)
    (hr : R=1-x1) (hsource : R*D0=(d*P+c*n)*T+c*f+P*p)
    (hrow3 : h*(1-V)-g*R=i+T-g3) :
    0 < T ∧ 0 < R ∧ R < 1 ∧ d*P*T < D0*R ∧ g*R < h := by
  have hlt : 0 < l*T := by linarith only [hUA, hua]
  have hT : 0 < T := (mul_pos_iff_of_pos_left hl).mp hlt
  have hright : 0 < (d*P+c*n)*T+c*f+P*p := by positivity
  have hR : 0 < R := (mul_pos_iff_of_pos_right hD).mp (hsource ▸ hright)
  have hextra : 0 < c*n*T+c*f+P*p := by positivity
  have hbound : d*P*T < D0*R := by nlinarith only [hsource, hextra]
  have hVnonneg : 0 ≤ h*V := mul_nonneg (le_of_lt hh) hV
  exact ⟨hT, hR, by linarith only [hr, hx1], hbound,
    by nlinarith only [hrow3, hi, hT, hg3, hVnonneg]⟩

/-- A positive intercept and one positive nonpositive-value witness force a
negative slope. Every nonpositive value then has a positive argument. -/
theorem affine_argument_positive (intercept slope witness y : ℝ)
    (hi : 0 < intercept) (hw : 0 < witness)
    (hvalue : intercept+slope*witness ≤ 0)
    (hy : intercept+slope*y ≤ 0) : 0 < y := by
  have hsprod : slope*witness < 0 := by linarith only [hi, hvalue]
  have hs : slope < 0 := by
    by_contra hn
    have hp := mul_nonneg (le_of_not_gt hn) (le_of_lt hw)
    linarith only [hsprod, hp]
  by_contra hn
  have hnonneg := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hs) (le_of_not_gt hn)
  linarith only [hi, hy, hnonneg]

/-- A positive terminal loss on face45 forces its actual shifted population
positive; the source bound then gives the terminal gain bound. -/
theorem terminal45_gain (P a b v y offset VC k m j D0 c dplus GC d T R : ℝ)
    (hP : 0 < P) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hk : 0 < k) (hm : 0 ≤ m) (hj : 0 < j) (hVC : 0 < VC)
    (hD : 0 < D0) (hc : 0 < c) (hdp : 0 < dplus) (hR : R < 1)
    (hsource : d*P*T < D0*R)
    (hrow0 : P*offset=a-b*v*y)
    (hrow4 : VC=k*y-1-m-j*offset)
    (hrow1 : P*GC=D0+(c*v+P*dplus)*y) : 0 < y ∧ d*T < GC := by
  have hy : 0 < y := by
    by_contra hn
    have hyn : y ≤ 0 := le_of_not_gt hn
    have hby : b*v*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hyn
    have hoffprod : 0 < P*offset := by linarith only [hrow0, ha, hby]
    have hoff : 0 < offset := (mul_pos_iff_of_pos_left hP).mp hoffprod
    have hky : k*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk) hyn
    have hjo : 0 < j*offset := mul_pos hj hoff
    linarith only [hrow4, hVC, hky, hm, hjo]
  have hDless := mul_lt_mul_of_pos_left hR hD
  have hinc : 0 < (c*v+P*dplus)*y := by positivity
  have hscaled : P*(d*T) < P*GC := by nlinarith only [hsource, hDless, hinc, hrow1]
  exact ⟨hy, (mul_lt_mul_iff_of_pos_left hP).mp hscaled⟩

/-- The44/46 terminal alternative needs only its actual positive y, the row0
residual, and resident equations. Individual terminal row0 signs are not used. -/
theorem terminal44_gain (a b c P D0 g h K q y R d T dplus GC g0 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hP : 0 < P)
    (hg : 0 < g) (hK : 0 < K) (hy : 0 < y) (hR : 0 < R)
    (hdp : 0 < dplus) (hg0 : g0 ≤ 0) (hh : g*R < h)
    (hsource : d*P*T < D0*R)
    (hresident : g*q=h+K*y)
    (hrow : b*GC+c*g0=(b+a*c)*q+c+b*dplus*y)
    (hcoef : (b+a*c)*P=b*D0+a*c) : d*T < GC := by
  have hKy : 0 < K*y := mul_pos hK hy
  have hq : R < q := (mul_lt_mul_iff_of_pos_left hg).mp
    (by nlinarith only [hresident, hh, hKy])
  have hcg0 : c*g0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hg0
  have hinc : 0 < c+b*dplus*y := by positivity
  have hqscaled := mul_lt_mul_of_pos_left hq (show 0 < b+a*c by positivity)
  have hGC : (b+a*c)*R < b*GC := by nlinarith only [hrow, hcg0, hinc, hqscaled]
  have hGCscaled := mul_lt_mul_of_pos_left hGC hP
  have hcoefR := congrArg (fun x : ℝ => x*R) hcoef
  have hpositive : 0 < a*c*R := by positivity
  have hsourceB := mul_lt_mul_of_pos_left hsource hb
  have hscaled : (P*b)*(d*T) < (P*b)*GC := by
    nlinarith only [hGCscaled, hcoefR, hpositive, hsourceB]
  exact (mul_lt_mul_iff_of_pos_left (mul_pos hP hb)).mp hscaled

/-- Source resident identities compensate for the new inhibitory coefficient.
Neither the difference u nor the gain GA is assumed positive. -/
theorem source_compensation
    (a e h j g k m n P XA delta u EB GA g3 : ℝ)
    (ha : 0 < a) (he : 0 < e) (hh : 0 < h) (hj : 0 < j)
    (hg : 0 < g) (hk : 0 < k) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hP : 0 < P) (hX : 0 < XA) (hd : 0 < delta)
    (hEB : 0 < EB) (hg3 : g3 ≤ 0)
    (hresident : EB = e*a*u-P*XA-n*delta)
    (hrows : e*h*GA+e*g3-j*h*EB =
      j*h*XA+(e*(h*k+1)+j*h*n)*delta+e*g*u+e*h*m*u) :
    0 < u ∧ 0 < GA ∧ (a*j+m)*EB < a*e*GA := by
  have hnegative : 0 ≤ P*XA+n*delta := by positivity
  have hprod : 0 < (e*a)*u := by nlinarith only [hresident, hEB, hnegative]
  have hu : 0 < u := (mul_pos_iff_of_pos_left (mul_pos he ha)).mp hprod
  have hcore : 0 < a*(j*h*XA+(e*(h*k+1)+j*h*n)*delta+e*g*u)+
      m*h*(P*XA+n*delta) := by positivity
  have hid : a*e*h*GA+a*e*g3-h*(a*j+m)*EB =
      a*(j*h*XA+(e*(h*k+1)+j*h*n)*delta+e*g*u)+
      m*h*(P*XA+n*delta) := by
    have hr := congrArg (fun t : ℝ => a*t) hrows
    have hr2 := congrArg (fun t : ℝ => m*h*t) hresident
    nlinarith only [hr, hr2]
  have hnonpos : a*e*g3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hg3
  have hscaled : 0 < h*(a*e*GA-(a*j+m)*EB) := by nlinarith only [hid, hcore, hnonpos]
  have hgap := (mul_pos_iff_of_pos_left hh).mp hscaled
  have hcoef : 0 < a*j+m := by positivity
  have hga : 0 < (a*e)*GA := lt_trans (mul_pos hcoef hEB) (by linarith only [hgap])
  exact ⟨hu, (mul_pos_iff_of_pos_left (mul_pos ha he)).mp hga, by linarith only [hgap]⟩

/-- The actual terminal residents make the strengthened comparison strict,
including a zero optional inhibitory coefficient. -/
theorem terminal_compensation
    (a e j v k m K g h X W C1 delta diff GD VC : ℝ)
    (ha : 0 < a) (he : 0 < e) (hj : 0 < j) (hv : 0 < v)
    (hk : 0 < k) (hm : 0 ≤ m) (hK : 0 < K) (hg : 0 < g)
    (hh : 0 < h) (hX : 0 < X) (hW : 0 < W)
    (hC : 0 ≤ C1) (hC1 : C1 < 1) (hGD : a*e < GD)
    (hbalance : K*delta = g*C1+h*W)
    (hgd : GD = X+e*diff+v*delta)
    (hvc : VC = j*diff+m*C1-k*delta-W) :
    0 < delta ∧ a*e*VC < (a*j+m)*GD := by
  have hpos : 0 < K*delta := by rw [hbalance]; positivity
  have hd : 0 < delta := (mul_pos_iff_of_pos_left hK).mp hpos
  have hbound : 0 < GD-a*e*C1 := by
    have hs : 0 < a*e*(1-C1) := mul_pos (mul_pos ha he) (sub_pos.mpr hC1)
    nlinarith only [hGD, hs]
  have hid : (a*j+m)*GD-a*e*VC =
      a*(j*X+(j*v+e*k)*delta+e*W)+m*(GD-a*e*C1) := by
    rw [hgd, hvc]
    ring
  have hstrict : 0 < (a*j+m)*GD-a*e*VC := by rw [hid]; positivity
  exact ⟨hd, by linarith only [hstrict]⟩

/-- The two compensated comparisons imply the first strict pair product. -/
theorem first_pair (x y GA GD EB VC : ℝ)
    (_hx : 0 < x) (hy : 0 < y) (hGA : 0 < GA) (hVC : 0 < VC)
    (hsource : y*EB < x*GA) (hterminal : x*VC < y*GD) :
    EB*VC < GA*GD := by
  have h1 := mul_lt_mul_of_pos_right hsource hVC
  have h2 := mul_lt_mul_of_pos_left hterminal hGA
  have hscaled : y*(EB*VC) < y*(GA*GD) := by nlinarith only [h1, h2]
  exact (mul_lt_mul_iff_of_pos_left hy).mp hscaled

/-- The actual face27 and57 populations yield the second strict pair product.
The possibly negative c-1 is never assumed positive. -/
theorem second_pair (d T Y c p z dplus GB GC UA ID : ℝ)
    (hd : 0 < d) (hT : 0 < T) (hY : 0 < Y)
    (hp : 0 ≤ p) (hz : 0 < z) (hdp : 0 < dplus)
    (hUA : 0 < UA) (hGC : d*T < GC)
    (hphysical : 0 < 1-c-p+d*Y)
    (hID : ID = c-1-dplus*z)
    (hbalance : T*GB-UA*Y = T+Y) : UA*ID < GB*GC := by
  have hGCpos : 0 < GC := lt_trans (mul_pos hd hT) hGC
  have hdy : c-1 < d*Y := by linarith only [hphysical, hp]
  have hid : ID < c-1 := by
    have hdz := mul_pos hdp hz
    nlinarith only [hID, hdz]
  have h1 := mul_lt_mul_of_pos_left hGC hY
  have h2 := mul_lt_mul_of_pos_left hdy hT
  have h3 := mul_lt_mul_of_pos_left hid hT
  have hcross : T*ID < Y*GC := by nlinarith only [h1, h2, h3]
  have hfirst : UA*Y < T*GB := by linarith only [hbalance, hT, hY]
  have hp1 := mul_lt_mul_of_pos_left hcross hUA
  have hp2 := mul_lt_mul_of_pos_right hfirst hGCpos
  have hscaled : T*(UA*ID) < T*(GB*GC) := by nlinarith only [hp1, hp2]
  exact (mul_lt_mul_iff_of_pos_left hT).mp hscaled

/-- Two saturated rows and a strict gain product force an ordering of masses. -/
theorem mass_product_lt (A B C D x y z w : ℝ)
    (_hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (_hw : 0 < w)
    (hgap : C*D < A*B) (h1 : A*x ≤ C*y) (h2 : B*z ≤ D*w) :
    x*z < y*w := by
  have hrow := mul_le_mul h1 h2 (le_of_lt (mul_pos hB hz)) (le_of_lt (mul_pos hC hy))
  have hstrict := mul_lt_mul_of_pos_right hgap (mul_pos hx hz)
  have hscaled : (C*D)*(x*z) < (C*D)*(y*w) := by nlinarith only [hrow, hstrict]
  exact (mul_lt_mul_iff_of_pos_left (mul_pos hC hD)).mp hscaled

/-- The four original saturated rows contradict the two strict pair products. -/
theorem saturated_rows_impossible (GA GD GB GC EB VC UA ID alpha beta gamma omega : ℝ)
    (hGA : 0 < GA) (hGD : 0 < GD) (hGB : 0 < GB) (hGC : 0 < GC)
    (hEB : 0 < EB) (hVC : 0 < VC) (hUA : 0 < UA) (hID : 0 < ID)
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma) (hw : 0 < omega)
    (hfirst : EB*VC < GA*GD) (hsecond : UA*ID < GB*GC)
    (hrow4 : GA*alpha ≤ VC*gamma) (hrow5 : GB*beta ≤ UA*alpha)
    (hrow1 : GC*gamma ≤ ID*omega) (hrow2 : GD*omega ≤ EB*beta) : False := by
  have hleft := mass_product_lt GA GD VC EB alpha gamma omega beta
    hGA hGD hVC hEB ha hc hw hb (by nlinarith only [hfirst]) hrow4 hrow2
  have hright := mass_product_lt GB GC UA ID beta alpha gamma omega
    hGB hGC hUA hID hb ha hc hw hsecond hrow5 hrow1
  nlinarith only [hleft, hright]

/-- Explicit reduced resident data. The disjunction is the two physical
terminal alternatives in the written proof. It is an input to this local
theorem, not a claim that Lean has enumerated the49 families. -/
structure ResidentData where
  (a b c d e f g h i j k l m n p : ℝ)
  (P D0 K v dplus Y z T R x1 V XA u deltaSource : ℝ)
  (X W C1 deltaTerminal diff y offset q y44 g044 : ℝ)
  (GA GD GB GC EB VC UA ID g3 g0 alpha beta gamma omega : ℝ)
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  hf : 0 < f
  hg : 0 < g
  hh : 0 < h
  hi : 0 < i
  hj : 0 < j
  hk : 0 < k
  hl : 0 < l
  hm : 0 ≤ m
  hn : 0 ≤ n
  hp : 0 ≤ p
  hPdef : P=1+b*e
  hDdef : D0=P+a*c*e
  hKdef : K=1+i*l
  hvdef : v=n+f*l
  hdpdef : dplus=d+p*l
  hY : 0 < Y
  hz : 0 < z
  hx1 : 0 < x1
  hV : 0 ≤ V
  hXA : 0 < XA
  hX : 0 < X
  hW : 0 < W
  hC1 : 0 ≤ C1
  halpha : 0 < alpha
  hbeta : 0 < beta
  hgamma : 0 < gamma
  homega : 0 < omega
  hGB : GB=1+l*Y
  hGD : GD=1+e*(a+b)+v*z
  hUA : UA=l*T-1
  hRdef : R=1-x1
  hsource : R*D0=(d*P+c*n)*T+c*f+P*p
  hsource3 : h*(1-V)-g*R=i+T-g3
  hdeltaSource : deltaSource=Y+T
  hEB : EB=e*a*u-P*XA-n*deltaSource
  hsourceRows : e*h*GA+e*g3-j*h*EB =
    j*h*XA+(e*(h*k+1)+j*h*n)*deltaSource+e*g*u+e*h*m*u
  hterminalBalance : K*deltaTerminal=g*C1+h*W
  hterminalGD : GD=X+e*diff+v*deltaTerminal
  hterminalVC : VC=j*diff+m*C1-k*deltaTerminal-W
  hface27 : 0 < 1-c-p+d*Y
  hID : ID=c-1-dplus*z
  hsecondBalance : T*GB-UA*Y=T+Y
  hg3 : g3 ≤ 0
  hg0 : g0 ≤ 0
  hrow4 : GA*alpha ≤ VC*gamma
  hrow5 : GB*beta ≤ UA*alpha
  hrow1 : GC*gamma ≤ ID*omega
  hrow2 : GD*omega ≤ EB*beta
  hterminal :
    (C1=0 ∧ P*offset=a-b*v*y ∧ VC=k*y-1-m-j*offset ∧
      P*GC=D0+(c*v+P*dplus)*y) ∨
    (C1=1-q ∧ g*q=h+K*y ∧ g0=P+a*q-b*v*y ∧
      b*GC+c*g0=(b+a*c)*q+c+b*dplus*y ∧
      K*y44=g-h ∧ g044=P+a-b*v*y44 ∧ g044 ≤ 0)

/-- Complete conditional exclusion: starting with explicit physical resident
identities and saturated rows, Lean derives all eight rate signs, both strict
pair products, and the contradiction. It assumes neither target comparison. -/
theorem resident_data_impossible (s : ResidentData) : False := by
  have ha := s.ha
  have hb := s.hb
  have hc := s.hc
  have hd := s.hd
  have he := s.he
  have hf := s.hf
  have hg := s.hg
  have hh := s.hh
  have hi := s.hi
  have hj := s.hj
  have hk := s.hk
  have hl := s.hl
  have hm := s.hm
  have hn := s.hn
  have hp := s.hp
  have hY := s.hY
  have hP : 0 < s.P := by rw [s.hPdef]; positivity
  have hD : 0 < s.D0 := by rw [s.hDdef]; positivity
  have hK : 0 < s.K := by rw [s.hKdef]; positivity
  have hv : 0 < s.v := by rw [s.hvdef]; positivity
  have hdp : 0 < s.dplus := by rw [s.hdpdef]; positivity
  have hGB : 0 < s.GB := by rw [s.hGB]; positivity
  have hGDbase : s.a*s.e < s.GD := by
    have hb := mul_pos s.he s.hb
    have hvz := mul_pos hv s.hz
    nlinarith only [s.hGD, hb, hvz]
  have hGD : 0 < s.GD := lt_trans (mul_pos s.ha s.he) hGDbase
  have hUA := loss_positive s.GB s.UA s.beta s.alpha hGB s.hbeta s.halpha s.hrow5
  have hEB := loss_positive s.GD s.EB s.omega s.beta hGD s.homega s.hbeta s.hrow2
  obtain ⟨hT, hR, hR1, hsource, hsourceH⟩ := source_bounds
    s.d s.P s.c s.n s.f s.p s.D0 s.l s.T s.R s.x1 s.h s.V s.g s.i s.g3 s.UA
    s.hd hP s.hc s.hn s.hf s.hp hD s.hl s.hx1 s.hh s.hV s.hi s.hg3 hUA
    s.hUA s.hRdef s.hsource s.hsource3
  have hdelta : 0 < s.deltaSource := by rw [s.hdeltaSource]; exact add_pos s.hY hT
  obtain ⟨_, hGA, hsourceGap⟩ := source_compensation
    s.a s.e s.h s.j s.g s.k s.m s.n s.P s.XA s.deltaSource s.u s.EB s.GA s.g3
    s.ha s.he s.hh s.hj s.hg s.hk s.hm s.hn hP s.hXA hdelta hEB s.hg3 s.hEB s.hsourceRows
  have hVC := loss_positive s.GA s.VC s.alpha s.gamma hGA s.halpha s.hgamma s.hrow4
  have hterminal : s.d*s.T < s.GC ∧ s.C1 < 1 := by
    rcases s.hterminal with h45 | h44
    · obtain ⟨hC, h0, h4, h1⟩ := h45
      have hgain := terminal45_gain s.P s.a s.b s.v s.y s.offset s.VC s.k s.m s.j
        s.D0 s.c s.dplus s.GC s.d s.T s.R hP s.ha s.hb hv s.hk s.hm s.hj hVC
        hD s.hc hdp hR1 hsource h0 h4 h1
      exact ⟨hgain.2, by rw [hC]; norm_num⟩
    · obtain ⟨hC, hq, h0, hrow, hy44, hg044, hg044sign⟩ := h44
      have hwprod : 0 < (s.b*s.v)*s.y44 := by
        nlinarith only [hg044, hg044sign, hP, s.ha]
      have hw : 0 < s.y44 := (mul_pos_iff_of_pos_left (mul_pos s.hb hv)).mp hwprod
      have hint : 0 < s.g*s.P+s.a*s.h := by positivity
      have hvalue0 : s.g*s.P+s.a*s.h+(s.a*s.K-s.g*s.b*s.v)*s.y44=s.g*s.g044 := by
        have ht := congrArg (fun t : ℝ => s.a*t) hy44
        have ht2 := congrArg (fun t : ℝ => s.g*t) hg044
        nlinarith only [ht, ht2]
      have hvalue : s.g*s.P+s.a*s.h+(s.a*s.K-s.g*s.b*s.v)*s.y=s.g*s.g0 := by
        have ht := congrArg (fun t : ℝ => s.a*t) hq
        have ht2 := congrArg (fun t : ℝ => s.g*t) h0
        nlinarith only [ht, ht2]
      have hy := affine_argument_positive (s.g*s.P+s.a*s.h) (s.a*s.K-s.g*s.b*s.v)
        s.y44 s.y hint hw
        (by rw [hvalue0]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt s.hg) hg044sign)
        (by rw [hvalue]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt s.hg) s.hg0)
      have hcoef : (s.b+s.a*s.c)*s.P=s.b*s.D0+s.a*s.c := by rw [s.hDdef, s.hPdef]; ring
      have hgain := terminal44_gain s.a s.b s.c s.P s.D0 s.g s.h s.K s.q s.y s.R
        s.d s.T s.dplus s.GC s.g0 s.ha s.hb s.hc hP s.hg hK hy hR hdp s.hg0
        hsourceH hsource hq hrow hcoef
      have hqpos : 0 < s.q := (mul_pos_iff_of_pos_left s.hg).mp
        (by rw [hq]; positivity)
      exact ⟨hgain, by linarith only [hC, hqpos]⟩
  have hGC : 0 < s.GC := lt_trans (mul_pos s.hd hT) hterminal.1
  have hID := loss_positive s.GC s.ID s.gamma s.omega hGC s.hgamma s.homega s.hrow1
  have hterminalGap := terminal_compensation s.a s.e s.j s.v s.k s.m s.K s.g s.h
    s.X s.W s.C1 s.deltaTerminal s.diff s.GD s.VC s.ha s.he s.hj hv s.hk s.hm
    hK s.hg s.hh s.hX s.hW s.hC1 hterminal.2 hGDbase s.hterminalBalance s.hterminalGD s.hterminalVC
  have hfirst := first_pair (s.a*s.e) (s.a*s.j+s.m) s.GA s.GD s.EB s.VC
    (mul_pos s.ha s.he) (by positivity) hGA hVC hsourceGap hterminalGap.2
  have hsecond := second_pair s.d s.T s.Y s.c s.p s.z s.dplus s.GB s.GC s.UA s.ID
    s.hd hT s.hY s.hp s.hz hdp hUA hterminal.1 s.hface27 s.hID s.hsecondBalance
  exact saturated_rows_impossible s.GA s.GD s.GB s.GC s.EB s.VC s.UA s.ID
    s.alpha s.beta s.gamma s.omega hGA hGD hGB hGC hEB hVC hUA hID
    s.halpha s.hbeta s.hgamma s.homega hfirst hsecond s.hrow4 s.hrow5 s.hrow1 s.hrow2

end Maths.SixSpeciesClassification.AveragedPopulationExclusion
