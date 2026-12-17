import Maths.SixSpeciesClassification.Hybrid.ExtraBEIsolated

/-! Growth comparisons in the original six local coordinates A through F.
An additional nonnegative C to B coefficient changes only the B equation.
The F to E coefficient u and the D to A coefficient a may both vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.ExtraCB
open Joint60Support (Species)
open Joint60Support.Species
open ExtraBE (Parameters rate Fits)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option Elab.async false

abbrev Pop := Species → ℝ

def growth (p : Parameters) (t : ℝ) (x : Pop) (i : Species) : ℝ :=
  if i = B then rate p x B + t * x C else rate p x i

theorem unchanged (p : Parameters) (t : ℝ) (x : Pop) {i : Species} (h : i ≠ B) :
    growth p t x i = rate p x i := by simp [growth,h]

theorem withoutC (p : Parameters) (t : ℝ) {x : Pop} (h : x C = 0) :
    growth p t x B = rate p x B := by simp [growth,h]

variable {p : Parameters} {t : ℝ} {x y z : Pop}

/-- X = ACEF with weak D. Z = CDEF with weak B. -/
structure XZ (p : Parameters) (t : ℝ) (x z : Pop) : Prop where
  xa : Fits (x A) (rate p x A) .resident
  xb : x B = 0
  xc : Fits (x C) (rate p x C) .resident
  xd : Fits (x D) (rate p x D) .weak
  xe : rate p x E = 0
  xf : rate p x F = 0
  za : z A = 0
  zb : Fits (z B) (growth p t z B) .weak
  zc : Fits (z C) (rate p z C) .resident
  zd : Fits (z D) (rate p z D) .resident
  ze : Fits (z E) (rate p z E) .resident
  zf : rate p z F = 0

/-- The same requirements cover BF, BCF, BEF, BCEF, ABF and ABEF.
Only the final disjunction distinguishes a resident C from an absent C.
A resident species can supply a nonpositive rate by equality. -/
structure Middle (p : Parameters) (t : ℝ) (y : Pop) : Prop where
  ya : rate p y A ≤ 0
  yb : Fits (y B) (growth p t y B) .resident
  yc : rate p y C ≤ 0
  yd : Fits (y D) (rate p y D) .up
  ye : rate p y E ≤ 0
  pattern : y C = 0 ∨
    (rate p y C = 0 ∧ y A = 0 ∧ (y E = 0 ∨ rate p y E = 0))

theorem XZ.less (q : XZ p t x z) : x F < z F := by
  by_contra! bad
  have xf := q.xf
  have zf := q.zf
  rw [rate,q.xb,q.xd.1] at xf
  rw [rate,q.zb.1] at zf
  have cz : x C ≤ z C := by
    apply le_of_mul_le_mul_left _ p.hm
    linarith only [xf,zf,bad,mul_nonneg p.hn q.zd.1.le]
  have xd := q.xd.2
  have zd := q.zd.2
  rw [rate,q.xd.1] at xd
  rw [rate] at zd
  have ex : z E < x E := by
    apply lt_of_mul_lt_mul_left _ p.hi.le
    linarith only [xd,zd,q.zd.1,mul_le_mul_of_nonneg_left cz p.hh.le]
  have xc := q.xc.2
  have zc := q.zc.2
  rw [rate,q.xb] at xc
  rw [rate,q.zb.1] at zc
  linarith only [xc,zc,cz,mul_lt_mul_of_pos_left ex p.hf,mul_le_mul_of_nonneg_left bad p.hg]

theorem XZ.above (q : XZ p t x z) (s : Middle p t y) : y F < x F := by
  by_contra! bad
  have xc := q.xc.2
  have yc := s.yc
  rw [rate,q.xb] at xc
  rw [rate] at yc
  have ex : y E < x E := by
    by_contra! order
    have cy : x C ≤ y C := by
      linarith only [xc,yc,mul_nonneg p.he s.yb.1.le,
        mul_le_mul_of_nonneg_left bad p.hg,mul_le_mul_of_nonneg_left order p.hf.le]
    have xd := q.xd.2
    have yd := s.yd.2
    rw [rate,q.xd.1] at xd
    rw [rate,s.yd.1] at yd
    linarith only [xd,yd,mul_le_mul_of_nonneg_left order p.hi.le,
      mul_le_mul_of_nonneg_left cy p.hh.le]
  have xe := q.xe
  have ye := s.ye
  rw [rate,q.xb,q.xd.1] at xe
  rw [rate,s.yd.1] at ye
  have ax : y A < x A := by
    apply lt_of_mul_lt_mul_left _ p.hj
    linarith only [xe,ye,ex,mul_nonneg p.ho s.yb.1.le,mul_le_mul_of_nonneg_left bad p.hu]
  have xa := q.xa.2
  have ya := s.ya
  rw [rate,q.xd.1] at xa
  rw [rate,s.yd.1] at ya
  linarith only [xa,ya,ax,mul_lt_mul_of_pos_left ex p.hb,mul_le_mul_of_nonneg_left bad p.hc]

theorem XZ.below (q : XZ p t x z) (s : Middle p t y)
    (ht : 0 ≤ t) (he : p.e = 0) (ho : p.o = 0) : z F < y F := by
  by_contra! bad
  have cz : y C < z C := by
    rcases s.pattern with zero | ⟨yc,ya,ye⟩
    · rw [zero]
      exact q.zc.1
    have ez : y E < z E := by
      rcases ye with zero | ye
      · rw [zero]
        exact q.ze.1
      have ze := q.ze.2
      rw [rate,ya,s.yd.1,ho] at ye
      rw [rate,q.za,q.zb.1] at ze
      linarith only [ye,ze,mul_pos p.hk q.zd.1,mul_le_mul_of_nonneg_left bad p.hu]
    have zc := q.zc.2
    rw [rate,he] at yc
    rw [rate,q.zb.1] at zc
    linarith only [yc,zc,mul_lt_mul_of_pos_left ez p.hf,mul_le_mul_of_nonneg_left bad p.hg]
  have yb := s.yb.2
  have zb := q.zb.2
  simp only [growth,ite_true,rate,q.zb.1] at yb zb
  linarith only [yb,zb,s.yb.1,mul_le_mul_of_nonneg_left bad p.hd,
    mul_le_mul_of_nonneg_left cz.le ht]

theorem xtz (q : XZ p t x z) (s : Middle p t y)
    (ht : 0 ≤ t) (he : p.e = 0) (ho : p.o = 0) : False :=
  (q.less.trans (q.below s ht he ho)).not_ge (q.above s).le

/-- Here x is P, y is L and z is K. C is absent at P and K,
so the C to B term does not enter either B comparison. -/
structure CommonDF (p : Parameters) (x y z : Pop) : Prop where
  xb : Fits (x B) (rate p x B) .resident
  xc : Fits (x C) (rate p x C) .weak
  xe : 0 ≤ x E
  ya : 0 ≤ y A
  yb : y B = 0
  yc : Fits (y C) (rate p y C) .resident
  ye : Fits (y E) (rate p y E) .weak
  yf : rate p y F = 0
  zb : Fits (z B) (rate p z B) .weak
  zc : z C = 0
  ze : Fits (z E) (rate p z E) .resident
  zf : rate p z F = 0
  branch : z A = 0 ∨ (rate p z A = 0 ∧ rate p y A ≤ 0)

theorem CommonDF.order (q : CommonDF p x y z) : z F < y F ∧ z D < y D := by
  have xc := q.xc.2
  have yc := q.yc.2
  rw [rate,q.xc.1] at xc
  rw [rate,q.yb,q.ye.1] at yc
  have first : x F < y F := by
    apply lt_of_mul_lt_mul_left _ p.hg
    linarith only [xc,yc,q.yc.1,mul_nonneg p.he q.xb.1.le,mul_nonneg p.hf.le q.xe]
  have xb := q.xb.2
  have zb := q.zb.2
  rw [rate] at xb
  rw [rate,q.zb.1] at zb
  have second : z F < x F := by
    apply lt_of_mul_lt_mul_left _ p.hd
    linarith only [xb,zb,q.xb.1]
  have yf := q.yf
  have zf := q.zf
  rw [rate,q.yb] at yf
  rw [rate,q.zb.1,q.zc] at zf
  refine ⟨second.trans first,?_⟩
  apply lt_of_mul_lt_mul_left _ p.hn
  linarith only [yf,zf,first,second,mul_pos p.hm q.yc.1]

theorem common_df (q : CommonDF p x y z) : False := by
  obtain ⟨f,d⟩ := q.order
  have ye := q.ye.2
  have ze := q.ze.2
  rw [rate,q.yb,q.ye.1] at ye
  rw [rate,q.zb.1] at ze
  have a : y A < z A := by
    apply lt_of_mul_lt_mul_left _ p.hj
    linarith only [ye,ze,q.ze.1,mul_lt_mul_of_pos_left d p.hk,mul_le_mul_of_nonneg_left f.le p.hu]
  rcases q.branch with absent | ⟨za,ya⟩
  · exact (q.ya.trans_lt a).ne' absent
  rw [rate,q.ye.1] at ya
  rw [rate] at za
  linarith only [ya,za,a,mul_le_mul_of_nonneg_left d.le p.ha,
    mul_pos p.hb q.ze.1,mul_le_mul_of_nonneg_left f.le p.hc]

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``unchanged, ``withoutC, ``XZ.less, ``XZ.above, ``XZ.below, ``xtz, ``CommonDF.order, ``common_df] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.ExtraCB
