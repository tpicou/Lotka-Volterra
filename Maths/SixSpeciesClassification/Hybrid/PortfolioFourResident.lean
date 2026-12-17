import Maths.SixSpeciesClassification.Hybrid.PortfolioFourRaw
import Maths.SixSpeciesClassification.Hybrid.WallOptional
import Mathlib.Tactic.LinearCombination

/-! Point 2028, group 4. Direct elimination in the actual resident
equations, with the original row speeds. No determinant expansion and
no assumptions about rate signs on individual faces are needed. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFourResident
open Maths.Counterexample
open ProfileAFormalFaces (formalFace formalFace_absent formalRate_resident_of_principal)
open ProfileARowCertificates (maskFace)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def group : Finset Face := {maskFace 37, maskFace 38, maskFace 44, maskFace 52}

private def M (B : Interaction) (i j : Species) : ℝ := -B i j / -B i i

def rho (B : Interaction) (r : State) (S : Face) (i : Species) : ℝ :=
  rate B r S i / -B i i

structure Gains where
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
  m : ℝ
  n : ℝ
  p : ℝ

private def gains (C : Interaction) : Gains :=
  ⟨-C 2 0,C 2 1,C 0 3,-C 0 4,C 0 5,-C 1 2,-C 1 3,-C 1 5,
    C 2 3,-C 2 4,C 2 5,-C 3 5,C 4 5,-C 5 2,-C 5 4⟩

structure Nonneg (t : Gains) : Prop where
  a : 0 ≤ t.a
  b : 0 ≤ t.b
  c : 0 ≤ t.c
  d : 0 ≤ t.d
  e : 0 ≤ t.e
  f : 0 ≤ t.f
  g : 0 ≤ t.g
  h : 0 ≤ t.h
  i : 0 ≤ t.i
  j : 0 ≤ t.j
  k : 0 ≤ t.k
  l : 0 ≤ t.l
  m : 0 ≤ t.m
  n : 0 ≤ t.n
  p : 0 ≤ t.p

private structure Sparse (C : Interaction) : Prop where
  diag : ∀ i, C i i = 1
  z01 : C 0 1 = 0
  z02 : C 0 2 = 0
  z10 : C 1 0 = 0
  z14 : C 1 4 = 0
  z30 : C 3 0 = 0
  z31 : C 3 1 = 0
  z32 : C 3 2 = 0
  z34 : C 3 4 = 0
  z40 : C 4 0 = 0
  z41 : C 4 1 = 0
  z42 : C 4 2 = 0
  z43 : C 4 3 = 0
  z50 : C 5 0 = 0
  z51 : C 5 1 = 0
  z53 : C 5 3 = 0

private theorem extract {B : Interaction} (diag : ∀ i, B i i < 0)
    (fit : WallOptional.Fits (0x7e51e2104,0x540140100) B) :
    Sparse (M B) ∧ Nonneg (gains (M B)) := by
  have zero (i j : Species)
      (h : CondensedFacetRules.pattern 0x7e51e2104 0x540140100 i j = 0) :
      M B i j = 0 := by
    have z : B i j = 0 := (fit i j).elim id (fun g => g.1 h)
    rw [M,z,neg_zero,zero_div]
  have pos (i j : Species)
      (h : CondensedFacetRules.pattern 0x7e51e2104 0x540140100 i j = 1) :
      0 ≤ -M B i j := by
    have p : 0 ≤ B i j := (fit i j).elim (fun z => z.ge) (fun g => (g.2.1 h).le)
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p) (neg_pos.mpr (diag i)).le)
  have neg (i j : Species)
      (h : CondensedFacetRules.pattern 0x7e51e2104 0x540140100 i j = 2) :
      0 ≤ M B i j := by
    have p : B i j ≤ 0 := (fit i j).elim (fun z => z.le) (fun g => (g.2.2 h).le)
    exact div_nonneg (neg_nonneg.mpr p) (neg_pos.mpr (diag i)).le
  constructor
  · exact ⟨fun i => div_self (neg_pos.mpr (diag i)).ne',
      zero 0 1 (by decide +kernel),zero 0 2 (by decide +kernel),
      zero 1 0 (by decide +kernel),zero 1 4 (by decide +kernel),
      zero 3 0 (by decide +kernel),zero 3 1 (by decide +kernel),
      zero 3 2 (by decide +kernel),zero 3 4 (by decide +kernel),
      zero 4 0 (by decide +kernel),zero 4 1 (by decide +kernel),
      zero 4 2 (by decide +kernel),zero 4 3 (by decide +kernel),
      zero 5 0 (by decide +kernel),zero 5 1 (by decide +kernel),
      zero 5 3 (by decide +kernel)⟩
  · exact ⟨pos 2 0 (by decide +kernel),neg 2 1 (by decide +kernel),
      neg 0 3 (by decide +kernel),pos 0 4 (by decide +kernel),
      neg 0 5 (by decide +kernel),pos 1 2 (by decide +kernel),
      pos 1 3 (by decide +kernel),pos 1 5 (by decide +kernel),
      neg 2 3 (by decide +kernel),pos 2 4 (by decide +kernel),
      neg 2 5 (by decide +kernel),pos 3 5 (by decide +kernel),
      neg 4 5 (by decide +kernel),pos 5 2 (by decide +kernel),
      pos 5 4 (by decide +kernel)⟩

private def row (C : Interaction) (x : State) (i : Species) : ℝ :=
  C i 0 * x 0 + (C i 1 * x 1 + (C i 2 * x 2 + (C i 3 * x 3 +
    (C i 4 * x 4 + C i 5 * x 5))))

private theorem expanded {B : Interaction} {q r : State}
    (eq : ∀ i, perCapita B r q i = 0) (S : Face) (i : Species) :
    rho B r S i = row (M B) (q - formalFace B r S) i := by
  have full : rate B r S i =
      ∑ j, -B i j * (q - formalFace B r S) j := by
    change r i + ∑ j, B i j * formalFace B r S j = _
    have h : r i + ∑ j, B i j * q j = 0 := eq i
    simp only [Pi.sub_apply,mul_sub,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    linarith only [h]
  have same : rho B r S i = ∑ j, M B i j * (q - formalFace B r S) j := by
    rw [rho,full,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [M,div_mul_eq_mul_div]
  rw [same]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

/-- The same rows, before eliminating the common pair of group 4.
Other groups on this signed template use different common residents. -/
structure Equations (t : Gains) (x y : State) : Prop where
  r0 : y 0 = x 0 + t.c*x 3 - t.d*x 4 + t.e*x 5
  r1 : y 1 = x 1 - t.f*x 2 - t.g*x 3 - t.h*x 5
  r2 : y 2 = -t.a*x 0 + t.b*x 1 + x 2 + t.i*x 3 - t.j*x 4 + t.k*x 5
  r3 : y 3 = x 3 - t.l*x 5
  r4 : y 4 = x 4 + t.m*x 5
  r5 : y 5 = x 5 - t.n*x 2 - t.p*x 4

theorem normalized {B : Interaction} {q r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x7e51e2104,0x540140100) B)
    (eq : ∀ i, perCapita B r q i = 0) :
    ∃ t : Gains, Nonneg t ∧ ∀ S, Equations t (q - formalFace B r S) (rho B r S) := by
  obtain ⟨s,hn⟩ := extract diag fit
  refine ⟨_,hn,fun S => ?_⟩
  have full := expanded eq S
  constructor
  · rw [full,row,s.diag,s.z01,s.z02]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z10,s.z14]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z30,s.z31,s.z32,s.z34]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z40,s.z41,s.z42,s.z43]
    dsimp only [gains]
    ring
  · rw [full,row,s.diag,s.z50,s.z51,s.z53]
    dsimp only [gains]
    ring

private def X (i : Species) : State →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def Z (t : Gains) : State →ₗ[ℝ] ℝ :=
  (-t.a) • X 0 + t.b • X 1 + t.i • X 3 - t.j • X 4

private def Q (t : Gains) : State →ₗ[ℝ] ℝ :=
  (1+t.k*t.n)⁻¹ • (t.n • Z t - t.p • X 4)

private def V (t : Gains) : State →ₗ[ℝ] ℝ :=
  (1+t.k*t.n)⁻¹ • (Z t + (t.k*t.p) • X 4)

private theorem Q_apply (t : Gains) (x : State) : Q t x =
    (t.n*(-t.a*x 0 + t.b*x 1 + t.i*x 3 - t.j*x 4) - t.p*x 4)/(1+t.k*t.n) := by
  rw [div_eq_mul_inv,mul_comm _ (1+t.k*t.n)⁻¹]
  rfl

private theorem V_apply (t : Gains) (x : State) : V t x =
    (-t.a*x 0 + t.b*x 1 + t.i*x 3 - t.j*x 4 + t.k*t.p*x 4)/(1+t.k*t.n) := by
  rw [div_eq_mul_inv,mul_comm _ (1+t.k*t.n)⁻¹]
  rfl

private def A0 (t : Gains) : State →ₗ[ℝ] ℝ :=
  X 0 + t.c • X 3 - t.d • X 4 - t.e • Q t

private def A1 (t : Gains) : State →ₗ[ℝ] ℝ :=
  X 1 - t.g • X 3 + t.f • V t + t.h • Q t

private def A3 (t : Gains) : State →ₗ[ℝ] ℝ := X 3 + t.l • Q t

private def A4 (t : Gains) : State →ₗ[ℝ] ℝ := X 4 - t.m • Q t

private theorem A0_apply (t : Gains) (x : State) :
    A0 t x = x 0 + t.c*x 3 - t.d*x 4 - t.e*Q t x := rfl

private theorem A1_apply (t : Gains) (x : State) :
    A1 t x = x 1 - t.g*x 3 + t.f*V t x + t.h*Q t x := rfl

private theorem A3_apply (t : Gains) (x : State) :
    A3 t x = x 3 + t.l*Q t x := rfl

private theorem A4_apply (t : Gains) (x : State) :
    A4 t x = x 4 - t.m*Q t x := rfl

private structure Reduced (t : Gains) (x y : State) : Prop where
  r0 : y 0 = A0 t x
  r1 : y 1 = A1 t x
  r3 : y 3 = A3 t x
  r4 : y 4 = A4 t x

private theorem schur {C : Interaction} (s : Sparse C) (nn : Nonneg (gains C))
    {x y : State} (full : ∀ i, y i = row C x i) (z2 : y 2 = 0) (z5 : y 5 = 0) :
    Reduced (gains C) x y := by
  let t := gains C
  have hd : 0 < 1+t.k*t.n := add_pos_of_pos_of_nonneg one_pos (mul_nonneg nn.k nn.n)
  have r2 : x 2 + t.k*x 5 + (-t.a*x 0 + t.b*x 1 + t.i*x 3 - t.j*x 4) = 0 := by
    have h := (full 2).symm.trans z2
    rw [row,s.diag] at h
    dsimp only [t,gains]
    linear_combination h
  have r5 : x 5 - t.n*x 2 - t.p*x 4 = 0 := by
    have h := (full 5).symm.trans z5
    rw [row,s.diag,s.z50,s.z51,s.z53] at h
    dsimp only [t,gains]
    linear_combination h
  have v2 : x 2 = -V t x := by
    rw [V_apply,← neg_div,eq_div_iff hd.ne']
    linear_combination r2 - t.k*r5
  have v5 : x 5 = -Q t x := by
    rw [Q_apply,← neg_div,eq_div_iff hd.ne']
    linear_combination t.n*r2 + r5
  constructor
  · rw [A0_apply,full,row,s.diag,s.z01,s.z02,v5]
    dsimp only [t,gains]
    ring
  · rw [A1_apply,full,row,s.diag,s.z10,s.z14,v2,v5]
    dsimp only [t,gains]
    ring
  · rw [A3_apply,full,row,s.diag,s.z30,s.z31,s.z32,s.z34,v5]
    dsimp only [t,gains]
    ring
  · rw [A4_apply,full,row,s.diag,s.z40,s.z41,s.z42,s.z43,v5]
    dsimp only [t,gains]
    ring

private theorem mass {w : Face → ℝ} (nn : ∀ S, 0 ≤ w S)
    (total : ∑ S, w S = 1) (support : ∀ S, 0 < w S → S ∈ group) :
    w (maskFace 37) + w (maskFace 38) + w (maskFace 44) + w (maskFace 52) = 1 := by
  have h : ∑ S ∈ group, w S = 1 := by
    rw [← total]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    exact le_antisymm (not_lt.mp fun hp => hS (support S hp)) (nn S)
  rw [group,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel),Finset.sum_singleton] at h
  simpa only [add_assoc] using h

private theorem normalize {w0 w1 w3 w4 d0 d1 d3 d4 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (sum : w0 + w1 + w3 + w4 = 1)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd3 : 0 < d3) (hd4 : 0 < d4) :
    ∃ u0 u1 u3 u4 : ℝ, 0 ≤ u0 ∧ 0 ≤ u1 ∧ 0 ≤ u3 ∧ 0 ≤ u4 ∧
      0 < u0 + u1 + u3 + u4 ∧ u0*d0 = w0 ∧ u1*d1 = w1 ∧ u3*d3 = w3 ∧ u4*d4 = w4 := by
  have h0 := div_nonneg hw0 hd0.le
  have h1 := div_nonneg hw1 hd1.le
  have h3 := div_nonneg hw3 hd3.le
  have h4 := div_nonneg hw4 hd4.le
  have e0 := div_mul_cancel₀ w0 hd0.ne'
  have e1 := div_mul_cancel₀ w1 hd1.ne'
  have e3 := div_mul_cancel₀ w3 hd3.ne'
  have e4 := div_mul_cancel₀ w4 hd4.ne'
  refine ⟨_,_,_,_,h0,h1,h3,h4,?_,e0,e1,e3,e4⟩
  by_contra! bad
  have z0 : w0/d0 = 0 := by linarith only [bad,h0,h1,h3,h4]
  have z1 : w1/d1 = 0 := by linarith only [bad,h0,h1,h3,h4]
  have z3 : w3/d3 = 0 := by linarith only [bad,h0,h1,h3,h4]
  have z4 : w4/d4 = 0 := by linarith only [bad,h0,h1,h3,h4]
  rw [z0,zero_mul] at e0
  rw [z1,zero_mul] at e1
  rw [z3,zero_mul] at e3
  rw [z4,zero_mul] at e4
  linarith only [sum,e0,e1,e3,e4]

private def avg (B : Interaction) (r : State) (w : Face → ℝ) : State :=
  ∑ S, w S • formalFace B r S

private theorem coord {B : Interaction} {r q : State} {w : Face → ℝ}
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (nn : ∀ S, 0 ≤ w S) (support : ∀ S, 0 < w S → S ∈ group)
    (i : Species) (U : Face) (mem : i ∈ U) (unique : ∀ S ∈ group, i ∈ S → S = U)
    (A : State →ₗ[ℝ] ℝ) (rowU : rho B r U i = A (q - formalFace B r U))
    {u d : ℝ} (weight : u*d = w U) (diag : A (formalFace B r U) = d*formalFace B r U i) :
    avg B r w i = u*A q := by
  have res : rho B r U i = 0 := by
    have h : rate B r U i = 0 := formalRate_resident_of_principal B r principal U i mem
    rw [rho,h,zero_div]
  rw [res,map_sub,diag] at rowU
  have eq := sub_eq_zero.mp rowU.symm
  rw [eq,← mul_assoc,weight,avg,Finset.sum_apply,Finset.sum_eq_single U]
  · rfl
  · intro S _ diff
    by_cases hp : 0 < w S
    · have absent : i ∉ S := fun h => diff (unique S (support S hp) h)
      rw [Pi.smul_apply,formalFace_absent B r S i absent,smul_zero]
    · have zero := le_antisymm (not_lt.mp hp) (nn S)
      rw [zero,zero_smul,Pi.zero_apply]
  · intro h
    exact (h (Finset.mem_univ U)).elim

private theorem average_row {B : Interaction} {r q : State} {w : Face → ℝ}
    (diag : ∀ i, B i i < 0) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group)
    (i : Species) (mean : ∑ S, w S * rate B r S i ≤ 0)
    (A : State →ₗ[ℝ] ℝ) (rows : ∀ S ∈ group, rho B r S i = A (q - formalFace B r S)) :
    A q - A (avg B r w) ≤ 0 := by
  have same : ∑ S, w S * (A q - A (formalFace B r S)) =
      (∑ S, w S * rate B r S i) / -B i i := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hp : 0 < w S
    · rw [← map_sub,← rows S (support S hp),rho,mul_div_assoc]
    · rw [le_antisymm (not_lt.mp hp) (nn S),zero_mul,zero_mul,zero_div]
  have h := div_nonpos_of_nonpos_of_nonneg mean (neg_pos.mpr (diag i)).le
  rw [← same] at h
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total,one_mul] at h
  simpa only [avg,map_sum,map_smul,smul_eq_mul] using h

/-- The four-face group admits no saturated mixture. We only require
the actual equations for an interior equilibrium and the formal resident
states. In particular, this also works for any subset of the group. -/
theorem not_saturated {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (0x7e51e2104,0x540140100) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨s,hn⟩ := extract diag fit
  let t := gains (M B)
  have both : ∀ S ∈ group, (2 : Species) ∈ S ∧ (5 : Species) ∈ S := by decide +kernel
  have rows (S : Face) (hs : S ∈ group) :
      Reduced t (q - formalFace B r S) (rho B r S) := by
    have res (i : Species) (hi : i ∈ S) : rho B r S i = 0 := by
      have h : rate B r S i = 0 := formalRate_resident_of_principal B r principal S i hi
      rw [rho,h,zero_div]
    exact schur s hn (expanded eq S) (res 2 (both S hs).1) (res 5 (both S hs).2)
  have hd : 0 < 1+t.k*t.n := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hn.k hn.n)
  have d0 : 0 < 1+t.e*(t.n*t.a/(1+t.k*t.n)) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hn.e (div_nonneg (mul_nonneg hn.n hn.a) hd.le))
  have d1 : 0 < 1+(t.f+t.h*t.n)*(t.b/(1+t.k*t.n)) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (add_nonneg hn.f (mul_nonneg hn.h hn.n)) (div_nonneg hn.b hd.le))
  have d3 : 0 < 1+t.l*(t.n*t.i/(1+t.k*t.n)) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hn.l (div_nonneg (mul_nonneg hn.n hn.i) hd.le))
  have d4 : 0 < 1+t.m*((t.n*t.j+t.p)/(1+t.k*t.n)) := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hn.m (div_nonneg (add_nonneg (mul_nonneg hn.n hn.j) hn.p) hd.le))
  have sum := mass nn total support
  obtain ⟨u0,u1,u3,u4,hu0,hu1,hu3,hu4,hu,e0,e1,e3,e4⟩ :=
    normalize (nn _) (nn _) (nn _) (nn _) sum d0 d1 d3 d4
  have zero (S : Face) (i : Species) (h : i ∉ S) := formalFace_absent B r S i h
  have c0 := coord principal nn support 0 (maskFace 37) (by decide +kernel) (by decide +kernel)
    (A0 t) (rows (maskFace 37) (by decide +kernel)).r0 e0 (by
      rw [A0_apply,Q_apply,zero (maskFace 37) 1 (by decide +kernel),
        zero (maskFace 37) 3 (by decide +kernel),zero (maskFace 37) 4 (by decide +kernel)]
      ring)
  have c1 := coord principal nn support 1 (maskFace 38) (by decide +kernel) (by decide +kernel)
    (A1 t) (rows (maskFace 38) (by decide +kernel)).r1 e1 (by
      rw [A1_apply,Q_apply,V_apply,zero (maskFace 38) 0 (by decide +kernel),
        zero (maskFace 38) 3 (by decide +kernel),zero (maskFace 38) 4 (by decide +kernel)]
      ring)
  have c3 := coord principal nn support 3 (maskFace 44) (by decide +kernel) (by decide +kernel)
    (A3 t) (rows (maskFace 44) (by decide +kernel)).r3 e3 (by
      rw [A3_apply,Q_apply,zero (maskFace 44) 0 (by decide +kernel),
        zero (maskFace 44) 1 (by decide +kernel),zero (maskFace 44) 4 (by decide +kernel)]
      ring)
  have c4 := coord principal nn support 4 (maskFace 52) (by decide +kernel) (by decide +kernel)
    (A4 t) (rows (maskFace 52) (by decide +kernel)).r4 e4 (by
      rw [A4_apply,Q_apply,zero (maskFace 52) 0 (by decide +kernel),
        zero (maskFace 52) 1 (by decide +kernel),zero (maskFace 52) 3 (by decide +kernel)]
      ring)
  let z := avg B r w
  refine PortfolioFourRaw.raw hn.a hn.b hn.c hn.d hn.e hn.f hn.g hn.h
    hn.i hn.j hn.k hn.l hn.m hn.n hn.p (W := 1) (hq 0) (hq 1) (hq 3) (hq 4)
    hu0 hu1 hu3 hu4 hu ?_ (Q_apply t q) (V_apply t q)
    (z0 := z 0) (z1 := z 1) (z3 := z 3) (z4 := z 4)
    c0 c1 c3 c4 (Q_apply t z) (V_apply t z) ?_ ?_ ?_ ?_
  · rw [e0,e1,e3,e4,sum]
  · rw [one_mul]
    exact average_row diag nn total support 0 (mean 0) (A0 t) (fun S hs => (rows S hs).r0)
  · rw [one_mul]
    exact average_row diag nn total support 1 (mean 1) (A1 t) (fun S hs => (rows S hs).r1)
  · rw [one_mul]
    exact average_row diag nn total support 3 (mean 3) (A3 t) (fun S hs => (rows S hs).r3)
  · rw [one_mul]
    exact average_row diag nn total support 4 (mean 4) (A4 t) (fun S hs => (rows S hs).r4)

open Lean Elab Command in
run_cmd do
  for decl in #[``normalized,``not_saturated] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFourResident
