import Maths.SixSpeciesClassification.Hybrid.NestedSigns

namespace Maths.SixSpeciesClassification.Hybrid.Nested
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop} {y z : Pop}

theorem weighted {w x : ℝ} (n : 0 ≤ w) (h : 0 < w → 0 ≤ x) : 0 ≤ w*x := by
  rcases n.eq_or_lt with e|e
  · rw [← e,zero_mul]
  · exact mul_nonneg n (h e)

theorem weighted_strict {w x : ℝ} (h : 0 < w → 0 < x) (p : 0 < w) : 0 < w*x :=
  mul_pos p (h p)

def mixb (w : ℕ → ℝ) (x : ℕ → Pop) : Pop :=
  fun i => (w 28 * x 28 i + w 30 * x 30 i) / (w 28 + w 30)

theorem scaleb (x : ℕ → Pop) (h : 0 < (w 28 + w 30)) (i : Fin 6) :
    (w 28 + w 30) * mixb w x i = w 28 * x 28 i + w 30 * x 30 i := by
  unfold mixb
  rw [mul_comm,div_mul_cancel₀ _ h.ne']

theorem rateb0 (p : Params) (x : ℕ → Pop) (h : 0 < (w 28 + w 30)) :
    (w 28 + w 30) * g0 p (mixb w x) = w 28 * g0 p (x 28) + w 30 * g0 p (x 30) := by
  unfold g0
  linarith only [scaleb x h 0,
    congrArg (fun v : ℝ => p.a*v) (scaleb x h 1),
    congrArg (fun v : ℝ => p.b*v) (scaleb x h 4),
    congrArg (fun v : ℝ => p.c*v) (scaleb x h 5)]

theorem rateb2 (p : Params) (x : ℕ → Pop) (h : 0 < (w 28 + w 30)) :
    (w 28 + w 30) * g2 p (mixb w x) = w 28 * g2 p (x 28) + w 30 * g2 p (x 30) := by
  unfold g2
  linarith only [scaleb x h 2,
    congrArg (fun v : ℝ => p.e*v) (scaleb x h 3)]

theorem rateb3 (p : Params) (x : ℕ → Pop) (h : 0 < (w 28 + w 30)) :
    (w 28 + w 30) * g3 p (mixb w x) = w 28 * g3 p (x 28) + w 30 * g3 p (x 30) := by
  unfold g3
  linarith only [scaleb x h 3,
    congrArg (fun v : ℝ => p.f*v) (scaleb x h 2),
    congrArg (fun v : ℝ => p.g*v) (scaleb x h 4),
    congrArg (fun v : ℝ => p.h*v) (scaleb x h 5)]

theorem rateb4 (p : Params) (x : ℕ → Pop) (h : 0 < (w 28 + w 30)) :
    (w 28 + w 30) * g4 p (mixb w x) = w 28 * g4 p (x 28) + w 30 * g4 p (x 30) := by
  unfold g4
  linarith only [scaleb x h 4,
    congrArg (fun v : ℝ => p.j*v) (scaleb x h 0),
    congrArg (fun v : ℝ => p.k*v) (scaleb x h 2),
    congrArg (fun v : ℝ => p.l*v) (scaleb x h 3),
    congrArg (fun v : ℝ => p.m*v) (scaleb x h 5)]

theorem rateb5 (p : Params) (x : ℕ → Pop) (h : 0 < (w 28 + w 30)) :
    (w 28 + w 30) * g5 p (mixb w x) = w 28 * g5 p (x 28) + w 30 * g5 p (x 30) := by
  unfold g5
  linarith only [scaleb x h 5,
    congrArg (fun v : ℝ => p.n*v) (scaleb x h 1),
    congrArg (fun v : ℝ => p.v*v) (scaleb x h 2),
    congrArg (fun v : ℝ => p.p*v) (scaleb x h 4)]

theorem popb0 (h : Table p w x) (u : 0 < (w 28 + w 30)) : mixb w x 0 = 0 := by
  have e := scaleb x u 0
  have z28 := zero_rate (h.nn 28) (fun a => (h.f28 a).x0)
  have z30 := zero_rate (h.nn 30) (fun a => (h.f30 a).x0)
  apply mul_left_cancel₀ u.ne'
  linarith only [e,z28,z30]

theorem popb1 (h : Table p w x) (u : 0 < (w 28 + w 30)) : 0 ≤ mixb w x 1 := by
  have e := scaleb x u 1
  have z28 := zero_rate (h.nn 28) (fun a => (h.f28 a).x1)
  have z30 := gain_nonneg (h.nn 30) (fun a => (h.f30 a).x1)
  apply nonneg_of_mul_nonneg_right _ u
  linarith only [e,z28,z30]

theorem popb2 (h : Table p w x) (u : 0 < (w 28 + w 30)) : 0 < mixb w x 2 := by
  have e := scaleb x u 2
  have g28 (a : 0 < w 28) := (h.f28 a).x2
  have z28 := gain_nonneg (h.nn 28) g28
  have g30 (a : 0 < w 30) := (h.f30 a).x2
  have z30 := gain_nonneg (h.nn 30) g30
  apply pos_of_mul_pos_right _ u.le
  have someMass : 0 < w 28 ∨ 0 < w 30 := by
    by_contra! neg
    obtain ⟨a28,a30⟩ := neg
    linarith only [u,a28,a30]
  rcases someMass with a|a
  · linarith only [e,weighted_strict g28 a,z28,z30]
  · linarith only [e,weighted_strict g30 a,z28,z30]

theorem popb3 (h : Table p w x) (u : 0 < (w 28 + w 30)) : 0 < mixb w x 3 := by
  have e := scaleb x u 3
  have g28 (a : 0 < w 28) := (h.f28 a).x3
  have z28 := gain_nonneg (h.nn 28) g28
  have g30 (a : 0 < w 30) := (h.f30 a).x3
  have z30 := gain_nonneg (h.nn 30) g30
  apply pos_of_mul_pos_right _ u.le
  have someMass : 0 < w 28 ∨ 0 < w 30 := by
    by_contra! neg
    obtain ⟨a28,a30⟩ := neg
    linarith only [u,a28,a30]
  rcases someMass with a|a
  · linarith only [e,weighted_strict g28 a,z28,z30]
  · linarith only [e,weighted_strict g30 a,z28,z30]

theorem popb4 (h : Table p w x) (u : 0 < (w 28 + w 30)) : 0 < mixb w x 4 := by
  have e := scaleb x u 4
  have g28 (a : 0 < w 28) := (h.f28 a).x4
  have z28 := gain_nonneg (h.nn 28) g28
  have g30 (a : 0 < w 30) := (h.f30 a).x4
  have z30 := gain_nonneg (h.nn 30) g30
  apply pos_of_mul_pos_right _ u.le
  have someMass : 0 < w 28 ∨ 0 < w 30 := by
    by_contra! neg
    obtain ⟨a28,a30⟩ := neg
    linarith only [u,a28,a30]
  rcases someMass with a|a
  · linarith only [e,weighted_strict g28 a,z28,z30]
  · linarith only [e,weighted_strict g30 a,z28,z30]

theorem popb5 (h : Table p w x) (u : 0 < (w 28 + w 30)) : mixb w x 5 = 0 := by
  have e := scaleb x u 5
  have z28 := zero_rate (h.nn 28) (fun a => (h.f28 a).x5)
  have z30 := zero_rate (h.nn 30) (fun a => (h.f30 a).x5)
  apply mul_left_cancel₀ u.ne'
  linarith only [e,z28,z30]

theorem eqb2 (h : Table p w x) (u : 0 < (w 28 + w 30)) : g2 p (mixb w x) = 0 := by
  apply mul_left_cancel₀ u.ne'
  rw [rateb2 p x u, mul_zero]
  rw [zero_rate (h.nn 28) (fun a => (h.f28 a).r2),
    zero_rate (h.nn 30) (fun a => (h.f30 a).r2)]
  simp only [add_zero]

theorem eqb3 (h : Table p w x) (u : 0 < (w 28 + w 30)) : g3 p (mixb w x) = 0 := by
  apply mul_left_cancel₀ u.ne'
  rw [rateb3 p x u, mul_zero]
  rw [zero_rate (h.nn 28) (fun a => (h.f28 a).r3),
    zero_rate (h.nn 30) (fun a => (h.f30 a).r3)]
  simp only [add_zero]

theorem eqb4 (h : Table p w x) (u : 0 < (w 28 + w 30)) : g4 p (mixb w x) = 0 := by
  apply mul_left_cancel₀ u.ne'
  rw [rateb4 p x u, mul_zero]
  rw [zero_rate (h.nn 28) (fun a => (h.f28 a).r4),
    zero_rate (h.nn 30) (fun a => (h.f30 a).r4)]
  simp only [add_zero]

def mixd (w : ℕ → ℝ) (x : ℕ → Pop) : Pop :=
  fun i => (w 34 * x 34 i + w 35 * x 35 i + w 50 * x 50 i) / (w 34 + w 35 + w 50)

theorem scaled (x : ℕ → Pop) (h : 0 < (w 34 + w 35 + w 50)) (i : Fin 6) :
    (w 34 + w 35 + w 50) * mixd w x i = w 34 * x 34 i + w 35 * x 35 i + w 50 * x 50 i := by
  unfold mixd
  rw [mul_comm,div_mul_cancel₀ _ h.ne']

theorem rated0 (p : Params) (x : ℕ → Pop) (h : 0 < (w 34 + w 35 + w 50)) :
    (w 34 + w 35 + w 50) * g0 p (mixd w x) = w 34 * g0 p (x 34) + w 35 * g0 p (x 35) + w 50 * g0 p (x 50) := by
  unfold g0
  linarith only [scaled x h 0,
    congrArg (fun v : ℝ => p.a*v) (scaled x h 1),
    congrArg (fun v : ℝ => p.b*v) (scaled x h 4),
    congrArg (fun v : ℝ => p.c*v) (scaled x h 5)]

theorem rated1 (p : Params) (x : ℕ → Pop) (h : 0 < (w 34 + w 35 + w 50)) :
    (w 34 + w 35 + w 50) * g1 p (mixd w x) = w 34 * g1 p (x 34) + w 35 * g1 p (x 35) + w 50 * g1 p (x 50) := by
  unfold g1
  linarith only [scaled x h 1,
    congrArg (fun v : ℝ => p.u*v) (scaled x h 4),
    congrArg (fun v : ℝ => p.d*v) (scaled x h 5)]

theorem rated3 (p : Params) (x : ℕ → Pop) (h : 0 < (w 34 + w 35 + w 50)) :
    (w 34 + w 35 + w 50) * g3 p (mixd w x) = w 34 * g3 p (x 34) + w 35 * g3 p (x 35) + w 50 * g3 p (x 50) := by
  unfold g3
  linarith only [scaled x h 3,
    congrArg (fun v : ℝ => p.f*v) (scaled x h 2),
    congrArg (fun v : ℝ => p.g*v) (scaled x h 4),
    congrArg (fun v : ℝ => p.h*v) (scaled x h 5)]

theorem rated4 (p : Params) (x : ℕ → Pop) (h : 0 < (w 34 + w 35 + w 50)) :
    (w 34 + w 35 + w 50) * g4 p (mixd w x) = w 34 * g4 p (x 34) + w 35 * g4 p (x 35) + w 50 * g4 p (x 50) := by
  unfold g4
  linarith only [scaled x h 4,
    congrArg (fun v : ℝ => p.j*v) (scaled x h 0),
    congrArg (fun v : ℝ => p.k*v) (scaled x h 2),
    congrArg (fun v : ℝ => p.l*v) (scaled x h 3),
    congrArg (fun v : ℝ => p.m*v) (scaled x h 5)]

theorem rated5 (p : Params) (x : ℕ → Pop) (h : 0 < (w 34 + w 35 + w 50)) :
    (w 34 + w 35 + w 50) * g5 p (mixd w x) = w 34 * g5 p (x 34) + w 35 * g5 p (x 35) + w 50 * g5 p (x 50) := by
  unfold g5
  linarith only [scaled x h 5,
    congrArg (fun v : ℝ => p.n*v) (scaled x h 1),
    congrArg (fun v : ℝ => p.v*v) (scaled x h 2),
    congrArg (fun v : ℝ => p.p*v) (scaled x h 4)]

theorem popd0 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : 0 ≤ mixd w x 0 := by
  have e := scaled x u 0
  have z34 := zero_rate (h.nn 34) (fun a => (h.f34 a).x0)
  have z35 := gain_nonneg (h.nn 35) (fun a => (h.f35 a).x0)
  have z50 := zero_rate (h.nn 50) (fun a => (h.f50 a).x0)
  apply nonneg_of_mul_nonneg_right _ u
  linarith only [e,z34,z35,z50]

theorem popd1 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : 0 < mixd w x 1 := by
  have e := scaled x u 1
  have g34 (a : 0 < w 34) := (h.f34 a).x1
  have z34 := gain_nonneg (h.nn 34) g34
  have g35 (a : 0 < w 35) := (h.f35 a).x1
  have z35 := gain_nonneg (h.nn 35) g35
  have g50 (a : 0 < w 50) := (h.f50 a).x1
  have z50 := gain_nonneg (h.nn 50) g50
  apply pos_of_mul_pos_right _ u.le
  have someMass : 0 < w 34 ∨ 0 < w 35 ∨ 0 < w 50 := by
    by_contra! neg
    obtain ⟨a34,a35,a50⟩ := neg
    linarith only [u,a34,a35,a50]
  rcases someMass with a|a|a
  · linarith only [e,weighted_strict g34 a,z34,z35,z50]
  · linarith only [e,weighted_strict g35 a,z34,z35,z50]
  · linarith only [e,weighted_strict g50 a,z34,z35,z50]

theorem popd2 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : mixd w x 2 = 0 := by
  have e := scaled x u 2
  have z34 := zero_rate (h.nn 34) (fun a => (h.f34 a).x2)
  have z35 := zero_rate (h.nn 35) (fun a => (h.f35 a).x2)
  have z50 := zero_rate (h.nn 50) (fun a => (h.f50 a).x2)
  apply mul_left_cancel₀ u.ne'
  linarith only [e,z34,z35,z50]

theorem popd3 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : mixd w x 3 = 0 := by
  have e := scaled x u 3
  have z34 := zero_rate (h.nn 34) (fun a => (h.f34 a).x3)
  have z35 := zero_rate (h.nn 35) (fun a => (h.f35 a).x3)
  have z50 := zero_rate (h.nn 50) (fun a => (h.f50 a).x3)
  apply mul_left_cancel₀ u.ne'
  linarith only [e,z34,z35,z50]

theorem popd4 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : 0 ≤ mixd w x 4 := by
  have e := scaled x u 4
  have z34 := zero_rate (h.nn 34) (fun a => (h.f34 a).x4)
  have z35 := zero_rate (h.nn 35) (fun a => (h.f35 a).x4)
  have z50 := gain_nonneg (h.nn 50) (fun a => (h.f50 a).x4)
  apply nonneg_of_mul_nonneg_right _ u
  linarith only [e,z34,z35,z50]

theorem popd5 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : 0 < mixd w x 5 := by
  have e := scaled x u 5
  have g34 (a : 0 < w 34) := (h.f34 a).x5
  have z34 := gain_nonneg (h.nn 34) g34
  have g35 (a : 0 < w 35) := (h.f35 a).x5
  have z35 := gain_nonneg (h.nn 35) g35
  have g50 (a : 0 < w 50) := (h.f50 a).x5
  have z50 := gain_nonneg (h.nn 50) g50
  apply pos_of_mul_pos_right _ u.le
  have someMass : 0 < w 34 ∨ 0 < w 35 ∨ 0 < w 50 := by
    by_contra! neg
    obtain ⟨a34,a35,a50⟩ := neg
    linarith only [u,a34,a35,a50]
  rcases someMass with a|a|a
  · linarith only [e,weighted_strict g34 a,z34,z35,z50]
  · linarith only [e,weighted_strict g35 a,z34,z35,z50]
  · linarith only [e,weighted_strict g50 a,z34,z35,z50]

theorem eqd1 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : g1 p (mixd w x) = 0 := by
  apply mul_left_cancel₀ u.ne'
  rw [rated1 p x u, mul_zero]
  rw [zero_rate (h.nn 34) (fun a => (h.f34 a).r1),
    zero_rate (h.nn 35) (fun a => (h.f35 a).r1),
    zero_rate (h.nn 50) (fun a => (h.f50 a).r1)]
  simp only [add_zero]

theorem eqd5 (h : Table p w x) (u : 0 < (w 34 + w 35 + w 50)) : g5 p (mixd w x) = 0 := by
  apply mul_left_cancel₀ u.ne'
  rw [rated5 p x u, mul_zero]
  rw [zero_rate (h.nn 34) (fun a => (h.f34 a).r5),
    zero_rate (h.nn 35) (fun a => (h.f35 a).r5),
    zero_rate (h.nn 50) (fun a => (h.f50 a).r5)]
  simp only [add_zero]

open Lean Elab Command in
run_cmd do
  for decl in #[``weighted, ``weighted_strict, ``scaleb, ``rateb0, ``rateb2, ``rateb3, ``rateb4, ``rateb5, ``popb0, ``popb1, ``popb2, ``popb3, ``popb4, ``popb5, ``eqb2, ``eqb3, ``eqb4, ``scaled, ``rated0, ``rated1, ``rated3, ``rated4, ``rated5, ``popd0, ``popd1, ``popd2, ``popd3, ``popd4, ``popd5, ``eqd1, ``eqd5] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Nested
