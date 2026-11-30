import Maths.SixSpeciesClassification.ProfileAUVExclusion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The literal profile A matrix and actual physical face mixtures. -/
namespace Maths.SixSpeciesClassification.ProfileAUVMatrix
open ProfileAUVExclusion

abbrev State := Fin 6 → ℝ

def matrix (p : Parameters) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-1, p.a, p.u, 0, -p.b, p.c;
     -p.d, -1, p.e, 0, 0, p.v;
     0, 0, -1, -p.f, 0, p.g;
     0, 0, p.h, -1, p.i, 0;
     p.j, 0, 0, 0, -1, 0;
     -p.k, 0, 0, -p.l, 0, -1]

def intrinsic (p : Parameters) : State := fun i => -∑ j, matrix p i j

def growth (p : Parameters) (x : State) : State :=
  ![1-x 0+p.a*(x 1-1)-p.b*(x 4-1)+p.c*(x 5-1)+p.u*(x 2-1),
    1-x 1-p.d*(x 0-1)+p.e*(x 2-1)+p.v*(x 5-1),
    1-x 2-p.f*(x 3-1)+p.g*(x 5-1),
    1-x 3+p.h*(x 2-1)+p.i*(x 4-1),
    1-x 4+p.j*(x 0-1),
    1-x 5-p.k*(x 0-1)-p.l*(x 3-1)]

theorem growth_eq_perCapita (p : Parameters) (x : State) (i : Fin 6) :
    growth p x i = intrinsic p i + ∑ j, matrix p i j * x j := by
  fin_cases i <;> simp [growth, intrinsic, matrix, Fin.sum_univ_succ] <;> ring

def Present (mask : ℕ) (i : Fin 6) : Prop := mask.testBit i.val = true

instance presentDecidable (mask : ℕ) (i : Fin 6) : Decidable (Present mask i) :=
  inferInstanceAs (Decidable (mask.testBit i.val = true))

structure FacePhysical (p : Parameters) (mask : ℕ) (x : State) : Prop where
  absent : ∀ i, ¬ Present mask i → x i = 0
  positive : ∀ i, Present mask i → 0 < x i
  resident : ∀ i, Present mask i → growth p x i = 0

theorem FacePhysical.nonneg {p : Parameters} {mask : ℕ} {x : State}
    (hx : FacePhysical p mask x) (i : Fin 6) : 0 ≤ x i := by
  by_cases hi : Present mask i
  · exact le_of_lt (hx.positive i hi)
  · rw [hx.absent i hi]

theorem face15_equation {p : Parameters} {x : State} (hx : FacePhysical p 15 x) :
    (1+p.f*p.h)*x 3 = 1+p.h*(p.f-p.g)-p.i := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.absent 4 (by decide)
  have h5 := hx.absent 5 (by decide)
  simp [growth,h4,h5] at h2 h3
  linear_combination -p.h*h2-h3

theorem source_face_growth {p : Parameters} {mask : ℕ} {x : State}
    (hx : FacePhysical p mask x) (h2 : Present mask 2)
    (h3 : ¬ Present mask 3) (h5 : ¬ Present mask 5) :
    growth p x 3 = 1+p.h*(p.f-p.g)-p.i+p.i*x 4 := by
  have hr := hx.resident 2 h2
  have hz3 := hx.absent 3 h3
  have hz5 := hx.absent 5 h5
  simp [growth,hz3,hz5] at hr ⊢
  linear_combination -p.h*hr

structure Weights where
  s : ℝ
  t : ℝ
  u : ℝ
  hs : 0 ≤ s
  ht : 0 ≤ t
  hu : 0 ≤ u
  normalized : s+t+u=1

def blend (w : Weights) (x y z : State) : State :=
  fun i => w.s*x i+w.t*y i+w.u*z i

theorem growth_blend (p : Parameters) (w : Weights) (x y z : State) (i : Fin 6) :
    growth p (blend w x y z) i =
      w.s*growth p x i+w.t*growth p y i+w.u*growth p z i := by
  fin_cases i <;> simp [growth, blend]
  · linear_combination -(1-p.a+p.b-p.c-p.u)*w.normalized
  · linear_combination -(1+p.d-p.e-p.v)*w.normalized
  · linear_combination -(1+p.f-p.g)*w.normalized
  · linear_combination -(1-p.h-p.i)*w.normalized
  · linear_combination -(1-p.j)*w.normalized
  · linear_combination -(1+p.k+p.l)*w.normalized

private theorem weighted_eq (w x y : ℝ) (hw : 0 ≤ w)
    (h : 0 < w → x=y) : w*x=w*y := by
  by_cases hz : w=0
  · simp [hz]
  · rw [h (lt_of_le_of_ne hw (Ne.symm hz))]

private theorem weighted_nonneg (w x : ℝ) (hw : 0 ≤ w)
    (h : 0 < w → 0 ≤ x) : 0 ≤ w*x := by
  by_cases hz : w=0
  · simp [hz]
  · exact mul_nonneg hw (h (lt_of_le_of_ne hw (Ne.symm hz)))

private theorem blend_positive (w : Weights) (x y z : ℝ)
    (hx : 0 < w.s → 0 < x) (hy : 0 < w.t → 0 < y) (hz : 0 < w.u → 0 < z) :
    0 < w.s*x+w.t*y+w.u*z := by
  have hs := weighted_nonneg w.s x w.hs (fun h => le_of_lt (hx h))
  have ht := weighted_nonneg w.t y w.ht (fun h => le_of_lt (hy h))
  have hu := weighted_nonneg w.u z w.hu (fun h => le_of_lt (hz h))
  by_cases h1 : 0 < w.s
  · have := mul_pos h1 (hx h1); linarith only [this, ht, hu]
  by_cases h2 : 0 < w.t
  · have := mul_pos h2 (hy h2); linarith only [this, hs, hu]
  have h3 : 0 < w.u := by linarith only [w.normalized, h1, h2]
  have := mul_pos h3 (hz h3)
  linarith only [this, hs, ht]

structure Mixture (p : Parameters) where
  sources : Weights
  terminals : Weights
  x7 : State
  x15 : State
  x23 : State
  x27 : State
  x57 : State
  x44 : State
  x45 : State
  x46 : State
  physical7 : 0 < sources.s → FacePhysical p 7 x7
  physical15 : 0 < sources.t → FacePhysical p 15 x15
  physical23 : 0 < sources.u → FacePhysical p 23 x23
  physical27 : FacePhysical p 27 x27
  physical57 : FacePhysical p 57 x57
  physical44 : 0 < terminals.s → FacePhysical p 44 x44
  physical45 : 0 < terminals.t → FacePhysical p 45 x45
  physical46 : 0 < terminals.u → FacePhysical p 46 x46

namespace Mixture
def A {p : Parameters} (v : Mixture p) : State := blend v.sources v.x7 v.x15 v.x23
def C {p : Parameters} (v : Mixture p) : State := blend v.terminals v.x44 v.x45 v.x46

theorem source_resident {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h7 : Present 7 i) (h15 : Present 15 i) (h23 : Present 23 i) :
    growth p v.A i=0 := by
  rw [A, growth_blend]
  have h1 := weighted_eq v.sources.s (growth p v.x7 i) 0 v.sources.hs
    (fun h => (v.physical7 h).resident i h7)
  have h2 := weighted_eq v.sources.t (growth p v.x15 i) 0 v.sources.ht
    (fun h => (v.physical15 h).resident i h15)
  have h3 := weighted_eq v.sources.u (growth p v.x23 i) 0 v.sources.hu
    (fun h => (v.physical23 h).resident i h23)
  simp only [mul_zero] at h1 h2 h3
  rw [h1, h2, h3]; ring

theorem terminal_resident {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h44 : Present 44 i) (h45 : Present 45 i) (h46 : Present 46 i) :
    growth p v.C i=0 := by
  rw [C, growth_blend]
  have h1 := weighted_eq v.terminals.s (growth p v.x44 i) 0 v.terminals.hs
    (fun h => (v.physical44 h).resident i h44)
  have h2 := weighted_eq v.terminals.t (growth p v.x45 i) 0 v.terminals.ht
    (fun h => (v.physical45 h).resident i h45)
  have h3 := weighted_eq v.terminals.u (growth p v.x46 i) 0 v.terminals.hu
    (fun h => (v.physical46 h).resident i h46)
  simp only [mul_zero] at h1 h2 h3
  rw [h1, h2, h3]; ring

theorem source_absent {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h7 : ¬ Present 7 i) (h15 : ¬ Present 15 i) (h23 : ¬ Present 23 i) : v.A i=0 := by
  have h1 := weighted_eq v.sources.s (v.x7 i) 0 v.sources.hs
    (fun h => (v.physical7 h).absent i h7)
  have h2 := weighted_eq v.sources.t (v.x15 i) 0 v.sources.ht
    (fun h => (v.physical15 h).absent i h15)
  have h3 := weighted_eq v.sources.u (v.x23 i) 0 v.sources.hu
    (fun h => (v.physical23 h).absent i h23)
  simp only [mul_zero] at h1 h2 h3
  dsimp [A, blend]; rw [h1,h2,h3]; ring

theorem terminal_absent {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h44 : ¬ Present 44 i) (h45 : ¬ Present 45 i) (h46 : ¬ Present 46 i) : v.C i=0 := by
  have h1 := weighted_eq v.terminals.s (v.x44 i) 0 v.terminals.hs
    (fun h => (v.physical44 h).absent i h44)
  have h2 := weighted_eq v.terminals.t (v.x45 i) 0 v.terminals.ht
    (fun h => (v.physical45 h).absent i h45)
  have h3 := weighted_eq v.terminals.u (v.x46 i) 0 v.terminals.hu
    (fun h => (v.physical46 h).absent i h46)
  simp only [mul_zero] at h1 h2 h3
  dsimp [C, blend]; rw [h1,h2,h3]; ring

theorem source_positive {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h7 : Present 7 i) (h15 : Present 15 i) (h23 : Present 23 i) : 0 < v.A i := by
  exact blend_positive v.sources _ _ _
    (fun h => (v.physical7 h).positive i h7)
    (fun h => (v.physical15 h).positive i h15)
    (fun h => (v.physical23 h).positive i h23)

theorem terminal_positive {p : Parameters} (v : Mixture p) (i : Fin 6)
    (h44 : Present 44 i) (h45 : Present 45 i) (h46 : Present 46 i) : 0 < v.C i := by
  exact blend_positive v.terminals _ _ _
    (fun h => (v.physical44 h).positive i h44)
    (fun h => (v.physical45 h).positive i h45)
    (fun h => (v.physical46 h).positive i h46)

theorem terminal_nonneg {p : Parameters} (v : Mixture p) (i : Fin 6) : 0 ≤ v.C i := by
  exact add_nonneg (add_nonneg
    (weighted_nonneg _ _ v.terminals.hs (fun h => (v.physical44 h).nonneg i))
    (weighted_nonneg _ _ v.terminals.ht (fun h => (v.physical45 h).nonneg i)))
    (weighted_nonneg _ _ v.terminals.hu (fun h => (v.physical46 h).nonneg i))

noncomputable def sourceBlock {p : Parameters} (hp : Positive p) (v : Mixture p) : SourceBlock p := by
  classical
  let F := 1+p.h*(p.f-p.g)-p.i
  let s15 := F/(1+p.f*p.h)
  let v23 := if 0 < v.sources.u then v.x23 4 else 0
  have hden : 0 < 1+p.f*p.h := by have := hp.f; have := hp.h; positivity
  have hs15 : 0 < v.sources.t → s15 = v.x15 3 := by
    intro hw
    apply (div_eq_iff (ne_of_gt hden)).2
    nlinarith only [face15_equation (v.physical15 hw)]
  have hv23 : 0 < v.sources.u → v23 = v.x23 4 := by
    intro hw; simp [v23,hw]
  refine {
    w7 := v.sources.s, w15 := v.sources.t, w23 := v.sources.u,
    s15 := s15, v23 := v23, F := F,
    A3 := v.A 3, A4 := v.A 4, G3 := growth p v.A 3,
    w7_nonneg := v.sources.hs, w15_nonneg := v.sources.ht,
    w23_nonneg := v.sources.hu, normalized := v.sources.normalized,
    v23_nonneg := ?_, physical15 := ?_, face7_growth := rfl,
    face15_resident := ?_, population3 := ?_, population4 := ?_, growth3 := ?_ }
  · by_cases hw : 0 < v.sources.u
    · rw [hv23 hw]; exact (v.physical23 hw).nonneg 4
    · simp [v23,hw]
  · intro hw; rw [hs15 hw]; exact (v.physical15 hw).positive 3 (by decide)
  · dsimp [s15]; field_simp
  · have h7 := weighted_eq _ _ _ v.sources.hs
      (fun h => (v.physical7 h).absent 3 (by decide))
    have h15 := weighted_eq _ _ _ v.sources.ht (fun h => (hs15 h).symm)
    have h23 := weighted_eq _ _ _ v.sources.hu
      (fun h => (v.physical23 h).absent 3 (by decide))
    dsimp [A,blend]; rw [h7,h15,h23]; ring
  · have h7 := weighted_eq _ _ _ v.sources.hs
      (fun h => (v.physical7 h).absent 4 (by decide))
    have h15 := weighted_eq _ _ _ v.sources.ht
      (fun h => (v.physical15 h).absent 4 (by decide))
    have h23 := weighted_eq _ _ _ v.sources.hu (fun h => (hv23 h).symm)
    dsimp [A,blend]; rw [h7,h15,h23]; ring
  · have h7 := weighted_eq v.sources.s (growth p v.x7 3) F v.sources.hs (by
      intro hw
      have h := source_face_growth (v.physical7 hw) (by decide) (by decide) (by decide)
      rw [(v.physical7 hw).absent 4 (by decide)] at h
      simpa [F] using h)
    have h15 := weighted_eq v.sources.t (growth p v.x15 3) 0 v.sources.ht
      (fun h => (v.physical15 h).resident 3 (by decide))
    have h23 := weighted_eq v.sources.u (growth p v.x23 3) (F+p.i*v23) v.sources.hu (by
      intro hw; rw [hv23 hw]
      exact source_face_growth (v.physical23 hw) (by decide) (by decide) (by decide))
    rw [A,growth_blend,h7,h15,h23]; ring

noncomputable def residentData {p : Parameters} (hp : Positive p) (v : Mixture p) :
    ResidentData p := by
  have A0 := v.source_resident 0 (by decide) (by decide) (by decide)
  have A1 := v.source_resident 1 (by decide) (by decide) (by decide)
  have A2 := v.source_resident 2 (by decide) (by decide) (by decide)
  have A5 := v.source_absent 5 (by decide) (by decide) (by decide)
  have B0 := v.physical27.resident 0 (by decide)
  have B1 := v.physical27.resident 1 (by decide)
  have B3 := v.physical27.resident 3 (by decide)
  have B4 := v.physical27.resident 4 (by decide)
  have B2 := v.physical27.absent 2 (by decide)
  have B5 := v.physical27.absent 5 (by decide)
  have C2 := v.terminal_resident 2 (by decide) (by decide) (by decide)
  have C3 := v.terminal_resident 3 (by decide) (by decide) (by decide)
  have C5 := v.terminal_resident 5 (by decide) (by decide) (by decide)
  have C4 := v.terminal_absent 4 (by decide) (by decide) (by decide)
  have D0 := v.physical57.resident 0 (by decide)
  have D3 := v.physical57.resident 3 (by decide)
  have D4 := v.physical57.resident 4 (by decide)
  have D5 := v.physical57.resident 5 (by decide)
  have D1 := v.physical57.absent 1 (by decide)
  have D2 := v.physical57.absent 2 (by decide)
  simp [growth,A5,B2,B5,C4,D1,D2] at A0 A1 A2 B0 B1 B3 B4 C2 C3 C5 D0 D3 D4 D5
  have cd3 : v.C 3-v.x57 3=p.h*v.C 2-p.i*v.x57 4 := by
    linear_combination -C3+D3
  have cd5 : v.C 5-v.x57 5= -p.k*(v.C 0-v.x57 0)-p.l*(v.C 3-v.x57 3) := by
    linear_combination -C5+D5
  have bd4 : v.x57 4-v.x27 4=p.j*(v.x57 0-v.x27 0) := by
    linear_combination -D4+B4
  have bd3 : v.x57 3-v.x27 3=p.i*p.j*(v.x57 0-v.x27 0) := by
    linear_combination -D3+B3+p.i*bd4
  have d4eq : v.x57 4=1+p.j*(v.x57 0-1) := by linarith only [D4]
  have d3eq : v.x57 3=1-p.h+p.i*p.j*(v.x57 0-1) := by
    linear_combination -D3-p.i*D4
  have d5eq : v.x57 5=1+p.l*p.h-p.M*(v.x57 0-1) := by
    dsimp [Parameters.M]
    linear_combination -D5-p.l*d3eq
  have dt : (1+p.b*p.j+p.c*p.M)*(v.x57 0-1)=p.c*p.l*p.h-p.a-p.u := by
    linear_combination -D0-p.b*d4eq+p.c*d5eq
  have drate : growth p v.x57 2=p.H-(p.f*p.i*p.j+p.g*p.M)*(v.x57 0-1) := by
    simp [growth,D2,Parameters.H]
    linear_combination -p.f*d3eq+p.g*d5eq
  refine {
    source := v.sourceBlock hp,
    GA := growth p v.A 4, UA := -growth p v.A 5,
    EB := -growth p v.x27 2, GB := growth p v.x27 5,
    GC := growth p v.C 1, VC := -growth p v.C 4,
    GD := growth p v.x57 2, ID := -growth p v.x57 1,
    G0 := growth p v.C 0,
    middleShift := 1-v.x27 0, middle_resident := ?_, middle_rate := ?_, last_rate := ?_,
    sourceX := v.A 2, sourceT := v.A 0-v.x27 0,
    sourceV := v.x27 4-v.A 4, sourceR := v.x27 3-v.A 3,
    sourceX_pos := v.source_positive 2 (by decide) (by decide) (by decide),
    source_row0 := ?_, source_row4 := ?_, source_row2 := ?_, source_row3 := ?_,
    crossT := v.A 0-v.C 0, crossX := v.C 2-v.A 2,
    crossR := v.C 3-v.A 3, crossY := v.A 1-v.C 1, crossZ := v.C 5,
    terminalC3 := v.C 3,
    crossZ_pos := v.terminal_positive 5 (by decide) (by decide) (by decide),
    terminalC3_pos := v.terminal_positive 3 (by decide) (by decide) (by decide),
    crossR_actual := rfl, cross_row2 := ?_, cross_row3 := ?_, cross_row0 := ?_,
    cross_row1 := ?_, cross_row5 := ?_,
    terminalT := v.C 0-v.x57 0, terminalX := v.C 2,
    terminalW := v.x57 4, terminalY := v.C 1,
    terminalX_pos := v.terminal_positive 2 (by decide) (by decide) (by decide),
    terminalW_pos := v.physical57.positive 4 (by decide),
    terminalY_nonneg := v.terminal_nonneg 1,
    terminal_row0 := ?_, terminal_row4 := ?_, terminal_row2 := ?_,
    fixedT := v.x57 0-v.x27 0, fixedZ := v.x57 5, fixedBeta := v.x27 1,
    fixedZ_pos := v.physical57.positive 5 (by decide),
    fixedBeta_pos := v.physical27.positive 1 (by decide),
    fixed_row5 := ?_, fixed_row1 := ?_, fixed_row0 := ?_ }
  · dsimp [Parameters.Q,Parameters.P]
    linear_combination B0+p.a*B1-p.b*B4
  · simp [growth,B5]
    linear_combination p.l*B3+p.l*p.i*B4
  · dsimp [Parameters.N,Parameters.H,Parameters.M] at *
    linear_combination (1+p.b*p.j+p.c*(p.k+p.i*p.j*p.l))*drate-
      (p.f*p.i*p.j+p.g*(p.k+p.i*p.j*p.l))*dt
  · dsimp [Parameters.P]
    linear_combination -A0+B0-p.a*A1+p.a*B1
  · simp [growth]; linear_combination B4
  · simp [growth,B2,B5]; linear_combination -A2
  · change growth p v.A 3 = _
    simp [growth]; linear_combination B3
  · linear_combination A2-C2
  · change v.C 3-v.A 3 = p.h*(v.C 2-v.A 2)-p.i*(v.A 4)+growth p v.A 3
    simp [growth]; linear_combination -C3
  · change growth p v.C 0 = v.A 0-v.C 0-p.a*(v.A 1-v.C 1)+p.b*v.A 4+p.c*v.C 5+p.u*(v.C 2-v.A 2)
    simp [growth,C4]; linear_combination A0
  · simp [growth]; linear_combination A1
  · simp [growth,A5]; linear_combination -C5
  · simp [growth,C4,Parameters.K,Parameters.theta]
    linear_combination D0+p.c*cd5-p.c*p.l*cd3
  · simp [growth,C4]; linear_combination -D4
  · dsimp [Parameters.H]
    simp [growth,D2]
    linear_combination C2+(p.f+p.g*p.l)*cd3-p.g*cd5
  · simp [growth,B5,Parameters.M]
    linear_combination D5+p.l*bd3
  · simp [growth,D1,D2]; linear_combination -B1
  · linear_combination D0-B0+p.b*bd4

end Mixture

/-- The six actual componentwise growth inequalities. No reduced row or
missing-species sign is a hypothesis. -/
structure Saturated {p : Parameters} (v : Mixture p) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  eta : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  eta_pos : 0 < eta
  rows : ∀ i : Fin 6, alpha*growth p v.A i+beta*growth p v.x27 i+
    gamma*growth p v.C i+eta*growth p v.x57 i ≤ 0

noncomputable def Saturated.toResident {p : Parameters} {v : Mixture p}
    (s : Saturated v) (hp : Positive p) : ProfileAUVExclusion.Saturated (v.residentData hp) := by
  refine {
    alpha := s.alpha, beta := s.beta, gamma := s.gamma, eta := s.eta,
    alpha_pos := s.alpha_pos, beta_pos := s.beta_pos,
    gamma_pos := s.gamma_pos, eta_pos := s.eta_pos,
    row0 := ?_, row1 := ?_, row2 := ?_, row3 := ?_, row4 := ?_, row5 := ?_ }
  · have h := s.rows 0
    rw [v.source_resident 0 (by decide) (by decide) (by decide),
      v.physical27.resident 0 (by decide),v.physical57.resident 0 (by decide)] at h
    change s.gamma*growth p v.C 0 ≤ 0
    simpa using h
  · have h := s.rows 1
    rw [v.source_resident 1 (by decide) (by decide) (by decide),
      v.physical27.resident 1 (by decide)] at h
    change s.gamma*growth p v.C 1 ≤ s.eta*(-growth p v.x57 1)
    linarith only [h]
  · have h := s.rows 2
    rw [v.source_resident 2 (by decide) (by decide) (by decide),
      v.terminal_resident 2 (by decide) (by decide) (by decide)] at h
    change s.eta*growth p v.x57 2 ≤ s.beta*(-growth p v.x27 2)
    linarith only [h]
  · have h := s.rows 3
    rw [v.terminal_resident 3 (by decide) (by decide) (by decide),
      v.physical27.resident 3 (by decide),v.physical57.resident 3 (by decide)] at h
    change s.alpha*growth p v.A 3 ≤ 0
    simpa using h
  · have h := s.rows 4
    rw [v.physical27.resident 4 (by decide),v.physical57.resident 4 (by decide)] at h
    change s.alpha*growth p v.A 4 ≤ s.gamma*(-growth p v.C 4)
    linarith only [h]
  · have h := s.rows 5
    rw [v.terminal_resident 5 (by decide) (by decide) (by decide),
      v.physical57.resident 5 (by decide)] at h
    change s.beta*growth p v.x27 5 ≤ s.alpha*(-growth p v.A 5)
    linarith only [h]

/-- Excludes every nonempty source/terminal choice, with zero weights for
unselected faces and physical equilibrium assumptions only on selected faces. -/
theorem exclusion (p : Parameters) (hp : Positive p) (v : Mixture p)
    (s : Saturated v) : False := by
  exact ProfileAUVExclusion.exclusion p hp (v.residentData hp) (s.toResident hp)

theorem no_saturated (p : Parameters) (hp : Positive p) (v : Mixture p) :
    ¬ Nonempty (Saturated v) := by
  rintro ⟨s⟩
  exact exclusion p hp v s

#print axioms growth_eq_perCapita
#print axioms growth_blend
#print axioms exclusion
#print axioms no_saturated
end Maths.SixSpeciesClassification.ProfileAUVMatrix
