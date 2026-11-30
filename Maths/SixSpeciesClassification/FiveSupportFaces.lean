import Maths.SixSpeciesClassification.FiveSupportTransport

/-! Exact physical growth on the five supports, in common coordinates
for the positive input to row 2 and the positive input to row 5. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport
noncomputable section

structure Chart where
  T : ℝ
  D : ℝ
  DA : ℝ
  DB : ℝ
  r : ℝ
  L : ℝ
  U : ℝ
  V : ℝ
  G : ℝ
  F : ℝ
  H : ℝ
  J : ℝ
  K : ℝ
  M : ℝ
  W : ℝ
  loss49 : ℝ
  loss50 : ℝ

/-- f in this chart is the effective coefficient for the given face. -/
def chart (p : Coeff) : Chart :=
  let P := 1+p.a*p.i
  let Q := 1+p.b*p.g
  let T := 1+p.c*p.d
  let D := P+p.j*p.f
  let DA := P+p.k*p.h
  let DB := Q+p.k*p.h
  let r := 1-p.g+p.h
  let C := p.j*(p.d-p.e)-p.k-p.m
  let W := p.j+p.m+p.k*p.g
  let M := p.h*(p.j+p.m)-p.g*P
  let I := p.i-p.j-p.m
  let js := p.j+p.c*p.m
  let L := p.k*T+js*p.e
  let U := T*(1+p.i-p.k-p.m*p.l)+js*(p.f-p.e+p.d*p.l)
  { T, D, DA, DB, r, L, U, V := U+L*r, W, M
    F := D*(1-p.g)-p.h*C
    G := D+p.c*((p.d-p.e)*P+p.f*(p.k+p.m))+p.a*p.l*C
    H := (1+p.d)*DA+p.e*M+p.f*W
    J := DB+p.a*I*Q
    K := (1+p.d)*DB-(p.e*p.h+p.f*Q)*I
    loss49 := (p.c-1)*DA+p.a*p.l*W
    loss50 := (p.c-1+p.l)*DB }

def denominator (q : Chart) : Face → ℝ
  | .f12 | .f28 => q.T
  | .f41 => q.D
  | .f49 => q.DA
  | .f50 => q.DB

def numerator (p : Coeff) (q : Chart) : Face → Point
  | .f12 => ![(1-p.a)*q.T,(1+p.b)*q.T,0,0,q.r*q.T,q.U]
  | .f28 => ![(1-p.a)*q.T,(1+p.b-p.b*q.r)*q.T,0,0,0,q.V]
  | .f41 => ![0,(1+p.b)*q.D,q.G,0,q.F,0]
  | .f49 => ![0,q.DA-p.b*q.M,-q.loss49,q.H,0,0]
  | .f50 => ![q.J,0,-q.loss50,q.K,0,0]

/-- On each physical point the denominator times every growth row is the
listed numerator. Each linear combination eliminates its resident variables. -/
theorem physical_chart (p : Coeff) (F : Face) (y : Point) (hy : Resident p (residents F) y)
    (hn : p.n = 0) (hs : p.s = 0) (i : Fin 6) :
    denominator (chart p) F * rate p y i = numerator p (chart p) F i := by
  cases F
  case f12 =>
    have r2 := hy.equation 2 (by decide)
    have r3 := hy.equation 3 (by decide)
    have z0 := hy.absent 0 (by decide)
    have z1 := hy.absent 1 (by decide)
    have z4 := hy.absent 4 (by decide)
    have z5 := hy.absent 5 (by decide)
    fin_cases i
    · simp [rate, numerator, denominator, chart, *] at r2 r3 ⊢
      ring
    · simp [rate, numerator, denominator, chart, *] at r2 r3 ⊢
      ring
    · exact (congrArg (fun v => _ * v) r2).trans (mul_zero _)
    · exact (congrArg (fun v => _ * v) r3).trans (mul_zero _)
    · simp [rate, numerator, denominator, chart, *] at r2 r3 ⊢
      ring
    · simp [rate, numerator, denominator, chart, *] at r2 r3 ⊢
      linear_combination (-p.m + p.d*p.j) * r2 + (-p.j - p.c*p.m) * r3
  case f28 =>
    have r2 := hy.equation 2 (by decide)
    have r3 := hy.equation 3 (by decide)
    have r4 := hy.equation 4 (by decide)
    have z0 := hy.absent 0 (by decide)
    have z1 := hy.absent 1 (by decide)
    have z5 := hy.absent 5 (by decide)
    fin_cases i
    · simp [rate, numerator, denominator, chart, *] at r2 r3 r4 ⊢
      ring
    · simp [rate, numerator, denominator, chart, *] at r2 r3 r4 ⊢
      linear_combination (p.b + p.b*p.c*p.d) * r4
    · exact (congrArg (fun v => _ * v) r2).trans (mul_zero _)
    · exact (congrArg (fun v => _ * v) r3).trans (mul_zero _)
    · exact (congrArg (fun v => _ * v) r4).trans (mul_zero _)
    · simp [rate, numerator, denominator, chart, *] at r2 r3 r4 ⊢
      linear_combination (-p.m + p.d*p.j) * r2 + (-p.j - p.c*p.m) * r3 + (-p.k - p.e*p.j - p.c*p.e*p.m - p.c*p.d*p.k) * r4
  case f41 =>
    have r0 := hy.equation 0 (by decide)
    have r3 := hy.equation 3 (by decide)
    have r5 := hy.equation 5 (by decide)
    have z1 := hy.absent 1 (by decide)
    have z2 := hy.absent 2 (by decide)
    have z4 := hy.absent 4 (by decide)
    fin_cases i
    · exact (congrArg (fun v => _ * v) r0).trans (mul_zero _)
    · simp [rate, numerator, denominator, chart, *] at r0 r3 r5 ⊢
      ring
    · simp [rate, numerator, denominator, chart, *] at r0 r3 r5 ⊢
      linear_combination (-p.l - p.f*p.j*p.l - p.c*p.f*p.i) * r0 + (-p.c - p.a*p.j*p.l - p.a*p.c*p.i) * r3 + (p.c*p.f - p.a*p.l) * r5
    · exact (congrArg (fun v => _ * v) r3).trans (mul_zero _)
    · simp [rate, numerator, denominator, chart, *] at r0 r3 r5 ⊢
      linear_combination (-p.h*p.i) * r0 + (p.h*p.j) * r3 + (p.h) * r5
    · exact (congrArg (fun v => _ * v) r5).trans (mul_zero _)
  case f49 =>
    have r0 := hy.equation 0 (by decide)
    have r4 := hy.equation 4 (by decide)
    have r5 := hy.equation 5 (by decide)
    have z1 := hy.absent 1 (by decide)
    have z2 := hy.absent 2 (by decide)
    have z3 := hy.absent 3 (by decide)
    fin_cases i
    · exact (congrArg (fun v => _ * v) r0).trans (mul_zero _)
    · simp [rate, numerator, denominator, chart, *] at r0 r4 r5 ⊢
      linear_combination (p.b*p.h*p.i) * r0 + (p.b + p.a*p.b*p.i) * r4 + (-p.b*p.h) * r5
    · simp [rate, numerator, denominator, chart, *] at r0 r4 r5 ⊢
      linear_combination (-p.l - p.h*p.k*p.l) * r0 + (-p.a*p.k*p.l) * r4 + (-p.a*p.l) * r5
    · simp [rate, numerator, denominator, chart, *] at r0 r4 r5 ⊢
      linear_combination (-p.f*p.i - p.e*p.h*p.i) * r0 + (-p.e + p.f*p.k - p.a*p.e*p.i) * r4 + (p.f + p.e*p.h) * r5
    · exact (congrArg (fun v => _ * v) r4).trans (mul_zero _)
    · exact (congrArg (fun v => _ * v) r5).trans (mul_zero _)
  case f50 =>
    have r1 := hy.equation 1 (by decide)
    have r4 := hy.equation 4 (by decide)
    have r5 := hy.equation 5 (by decide)
    have z0 := hy.absent 0 (by decide)
    have z2 := hy.absent 2 (by decide)
    have z3 := hy.absent 3 (by decide)
    fin_cases i
    · simp [rate, numerator, denominator, chart, *] at r1 r4 r5 ⊢
      linear_combination (-p.a*p.g*p.k) * r1 + (-p.a*p.k) * r4 + (-p.a - p.a*p.b*p.g) * r5
    · exact (congrArg (fun v => _ * v) r1).trans (mul_zero _)
    · simp [rate, numerator, denominator, chart, *] at r1 r4 r5 ⊢
      ring
    · simp [rate, numerator, denominator, chart, *] at r1 r4 r5 ⊢
      linear_combination (-p.e*p.g + p.f*p.g*p.k) * r1 + (-p.e + p.f*p.k) * r4 + (p.f + p.e*p.h + p.b*p.f*p.g) * r5
    · exact (congrArg (fun v => _ * v) r4).trans (mul_zero _)
    · exact (congrArg (fun v => _ * v) r5).trans (mul_zero _)

end
end Maths.SixSpeciesClassification.FiveSupportTransport
