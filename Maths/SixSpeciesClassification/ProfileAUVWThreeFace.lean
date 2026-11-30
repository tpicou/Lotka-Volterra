import Maths.SixSpeciesClassification.ProfileAUVWExclusion

/-! Cofactor comparisons for mixtures carried by faces 39, 44/45/46 and 53.
The three rows are checked by polynomial identities in the displayed coefficients. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWThreeFace
open ProfileAUVWExclusion
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


def det (p : Parameters) : ℝ :=
  p.a * p.d * p.f * p.h + p.a * p.d * p.g * p.h * p.l + p.a * p.d + p.a * p.e * p.f * p.i * p.j + p.a * p.e * p.g * p.i * p.j * p.l + p.a * p.e * p.g * p.j * p.w + p.a * p.e * p.g * p.k + p.a * p.f * p.h * p.j * p.v * p.w + p.a * p.f * p.h * p.k * p.v + p.a * p.i * p.j * p.l * p.v + p.a * p.j * p.v * p.w + p.a * p.k * p.v + p.b * p.f * p.h * p.j + p.b * p.g * p.h * p.j * p.l + p.b * p.j + p.c * p.f * p.h * p.j * p.w + p.c * p.f * p.h * p.k + p.c * p.i * p.j * p.l + p.c * p.j * p.w + p.c * p.k + p.f * p.h + p.f * p.i * p.j * p.u + p.g * p.h * p.l + p.g * p.i * p.j * p.l * p.u + p.g * p.j * p.u * p.w + p.g * p.k * p.u + 1

def row1 (p : Parameters) : State :=
  ![-p.d * p.f * p.h - p.d * p.g * p.h * p.l - p.d - p.e * p.f * p.i * p.j - p.e * p.g * p.i * p.j * p.l - p.e * p.g * p.j * p.w - p.e * p.g * p.k - p.f * p.h * p.j * p.v * p.w - p.f * p.h * p.k * p.v - p.i * p.j * p.l * p.v - p.j * p.v * p.w - p.k * p.v,
     p.b * p.f * p.h * p.j + p.b * p.g * p.h * p.j * p.l + p.b * p.j + p.c * p.f * p.h * p.j * p.w + p.c * p.f * p.h * p.k + p.c * p.i * p.j * p.l + p.c * p.j * p.w + p.c * p.k + p.f * p.h + p.f * p.i * p.j * p.u + p.g * p.h * p.l + p.g * p.i * p.j * p.l * p.u + p.g * p.j * p.u * p.w + p.g * p.k * p.u + 1,
     p.b * p.e * p.j - p.b * p.h * p.j * p.l * p.v + p.c * p.d * p.h * p.l + p.c * p.e * p.i * p.j * p.l + p.c * p.e * p.j * p.w + p.c * p.e * p.k - p.d * p.u + p.e - p.h * p.l * p.v - p.i * p.j * p.l * p.u * p.v - p.j * p.u * p.v * p.w - p.k * p.u * p.v,
     -p.b * p.e * p.f * p.j - p.b * p.e * p.g * p.j * p.l - p.b * p.j * p.l * p.v + p.c * p.d * p.l - p.c * p.e * p.f * p.j * p.w - p.c * p.e * p.f * p.k + p.d * p.f * p.u + p.d * p.g * p.l * p.u - p.e * p.f - p.e * p.g * p.l + p.f * p.j * p.u * p.v * p.w + p.f * p.k * p.u * p.v - p.l * p.v,
     p.b * p.d * p.f * p.h + p.b * p.d * p.g * p.h * p.l + p.b * p.d + p.b * p.e * p.g * p.k + p.b * p.f * p.h * p.k * p.v + p.b * p.k * p.v + p.c * p.d * p.f * p.h * p.w + p.c * p.d * p.i * p.l + p.c * p.d * p.w - p.c * p.e * p.f * p.i * p.k + p.d * p.f * p.i * p.u + p.d * p.g * p.i * p.l * p.u + p.d * p.g * p.u * p.w - p.e * p.f * p.i - p.e * p.g * p.i * p.l - p.e * p.g * p.w - p.f * p.h * p.v * p.w + p.f * p.i * p.k * p.u * p.v - p.i * p.l * p.v - p.v * p.w,
     p.b * p.e * p.g * p.j + p.b * p.f * p.h * p.j * p.v + p.b * p.j * p.v - p.c * p.d * p.f * p.h - p.c * p.d - p.c * p.e * p.f * p.i * p.j - p.d * p.g * p.u + p.e * p.g + p.f * p.h * p.v + p.f * p.i * p.j * p.u * p.v + p.v]

def row3 (p : Parameters) : State :=
  ![-p.g * p.h * p.j * p.w - p.g * p.h * p.k + p.i * p.j,
     -p.a * (p.g * p.h * p.j * p.w + p.g * p.h * p.k - p.i * p.j),
     p.a * p.d * p.h + p.a * p.e * p.i * p.j + p.a * p.h * p.j * p.v * p.w + p.a * p.h * p.k * p.v + p.b * p.h * p.j + p.c * p.h * p.j * p.w + p.c * p.h * p.k + p.h + p.i * p.j * p.u,
     p.a * p.d + p.a * p.e * p.g * p.j * p.w + p.a * p.e * p.g * p.k + p.a * p.j * p.v * p.w + p.a * p.k * p.v + p.b * p.j + p.c * p.j * p.w + p.c * p.k + p.g * p.j * p.u * p.w + p.g * p.k * p.u + 1,
     -p.a * p.d * p.g * p.h * p.w + p.a * p.d * p.i + p.a * p.e * p.g * p.i * p.k + p.a * p.i * p.k * p.v + p.b * p.g * p.h * p.k + p.c * p.i * p.k - p.g * p.h * p.w + p.g * p.i * p.k * p.u + p.i,
     p.a * p.d * p.g * p.h + p.a * p.e * p.g * p.i * p.j + p.a * p.i * p.j * p.v + p.b * p.g * p.h * p.j + p.c * p.i * p.j + p.g * p.h + p.g * p.i * p.j * p.u]

def row4 (p : Parameters) : State :=
  ![p.j * (p.f * p.h + p.g * p.h * p.l + 1),
     p.a * p.j * (p.f * p.h + p.g * p.h * p.l + 1),
     p.j * (p.a * p.e - p.a * p.h * p.l * p.v - p.c * p.h * p.l + p.u),
     -p.j * (p.a * p.e * p.f + p.a * p.e * p.g * p.l + p.a * p.l * p.v + p.c * p.l + p.f * p.u + p.g * p.l * p.u),
     p.a * p.d * p.f * p.h + p.a * p.d * p.g * p.h * p.l + p.a * p.d + p.a * p.e * p.g * p.k + p.a * p.f * p.h * p.k * p.v + p.a * p.k * p.v + p.c * p.f * p.h * p.k + p.c * p.k + p.f * p.h + p.g * p.h * p.l + p.g * p.k * p.u + 1,
     p.j * (p.a * p.e * p.g + p.a * p.f * p.h * p.v + p.a * p.v + p.c * p.f * p.h + p.c + p.g * p.u)]

def upper13 (p : Parameters) : ℝ :=
  p.c * p.d * p.l + p.d * p.f * p.u + p.d * p.g * p.l * p.u + p.f * p.j * p.u * p.v * p.w + p.f * p.k * p.u * p.v

def upper34 (p : Parameters) : ℝ :=
  p.a * p.d * p.i + p.a * p.e * p.g * p.i * p.k + p.a * p.i * p.k * p.v + p.b * p.g * p.h * p.k + p.c * p.i * p.k + p.g * p.i * p.k * p.u + p.i

def upper41 (p : Parameters) : ℝ :=
  p.a * p.j * (p.f * p.h + p.g * p.h * p.l + 1)

theorem identity1 (p : Parameters) (x : State) :
    det p * (1-x 1) = ∑ j, row1 p j * growth p x j := by
  simp [det,row1,growth,Fin.sum_univ_succ]
  ring

theorem identity3 (p : Parameters) (x : State) :
    det p * (1-x 3) = ∑ j, row3 p j * growth p x j := by
  simp [det,row3,growth,Fin.sum_univ_succ]
  ring

theorem identity4 (p : Parameters) (x : State) :
    det p * (1-x 4) = ∑ j, row4 p j * growth p x j := by
  simp [det,row4,growth,Fin.sum_univ_succ]
  ring

theorem det_pos (p : Parameters) (hp : Positive p) :
    0 < det p := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [det]
  positivity

theorem diag1_pos (p : Parameters) (hp : Positive p) :
    0 < row1 p 1 := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [row1,Matrix.cons_val]
  positivity

theorem diag3_pos (p : Parameters) (hp : Positive p) :
    0 < row3 p 3 := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [row3,Matrix.cons_val]
  positivity

theorem diag4_pos (p : Parameters) (hp : Positive p) :
    0 < row4 p 4 := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [row4,Matrix.cons_val]
  positivity

theorem row40_pos (p : Parameters) (hp : Positive p) :
    0 < row4 p 0 := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [row4,Matrix.cons_val]
  positivity

theorem upper13_nonneg (p : Parameters) (hp : Positive p) :
    0 ≤ upper13 p := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [upper13]
  positivity

theorem bound13 (p : Parameters) (hp : Positive p) :
    row1 p 3 ≤ upper13 p := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [row1,upper13,Matrix.cons_val]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem upper34_nonneg (p : Parameters) (hp : Positive p) :
    0 ≤ upper34 p := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [upper34]
  positivity

theorem bound34 (p : Parameters) (hp : Positive p) :
    row3 p 4 ≤ upper34 p := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [row3,upper34,Matrix.cons_val]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem upper41_nonneg (p : Parameters) (hp : Positive p) :
    0 ≤ upper41 p := by
  rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
  simp only [upper41]
  positivity

theorem bound41 (p : Parameters) : row4 p 1 = upper41 p := by rfl

/-- The two contributions to the 3→4 cofactor are compared separately. -/
theorem product_bound (p : Parameters) (hp : Positive p) :
    upper13 p * upper34 p * upper41 p ≤ row1 p 1 * row3 p 3 * row4 p 4 := by
  let H := 1+p.h*(p.f+p.g*p.l)
  let P := p.c*p.l+p.u*(p.f+p.g*p.l)
  let Y := 1+p.a*p.d+p.k*(p.a*(p.v+p.e*p.g)+p.c+p.u*p.g)
  have lower1 : p.j*(p.i*P+p.b*H) ≤ row1 p 1 := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
    apply sub_nonneg.mp
    simp only [row1, Matrix.cons_val, P,H]
    ring_nf
    positivity
  have first : p.a*H*upper13 p*Y ≤ P*row3 p 3*row4 p 4 := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
    apply sub_nonneg.mp
    simp only [H,P,Y,upper13,row3,row4,Matrix.cons_val]
    ring_nf
    positivity
  have second : p.a*upper13 p*p.g*p.h*p.k ≤ row3 p 3*row4 p 4 := by
    rcases hp with ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl,hw,hu,hv⟩
    apply sub_nonneg.mp
    simp only [upper13,row3,row4,Matrix.cons_val]
    ring_nf
    positivity
  have hH : 0 ≤ H := by dsimp [H]; have := hp.h; have := hp.f; have := hp.g; have := hp.l; positivity
  have s1 := mul_le_mul_of_nonneg_left first (mul_nonneg hp.j.le hp.i.le)
  have s2 := mul_le_mul_of_nonneg_left second (mul_nonneg (mul_nonneg hp.j.le hp.b.le) hH)
  have s3 := mul_le_mul_of_nonneg_right lower1 (mul_nonneg (diag3_pos p hp).le (diag4_pos p hp).le)
  have e34 : upper34 p = p.i*Y+p.b*p.g*p.h*p.k := by dsimp [upper34,Y]; ring
  have e41 : upper41 p = p.a*p.j*H := by dsimp [upper41,H]; ring
  rw [e34,e41]
  linarith only [s1,s2,s3]

end
end Maths.SixSpeciesClassification.ProfileAUVWThreeFace
