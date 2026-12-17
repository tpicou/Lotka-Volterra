import Maths.SixSpeciesClassification.Hybrid.Nine1844ResidentRows
import Maths.SixSpeciesClassification.Hybrid.Nine1844Law

/-! Extract the scalar law from nine formal faces without choosing any
particular positive support. Faces 3 and 7 share coordinate 0. Faces 56
and 58 share their last three coordinates. These identities follow from
strictly positive block determinants even when some interactions vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioNine1844Resident
open Maths.Counterexample

noncomputable section
set_option maxHeartbeats 22000000
set_option maxRecDepth 10000

def data (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : Nine1844.Data :=
  ⟨g.a,g.b,g.ell,g.c,g.p,g.q,g.t,g.d,g.f,g.g,g.h,g.i,g.m,g.j,g.k,g.l,
    w 3,w 7,w 11,w 13,w 28,w 30,w 56,w 58,
    x 3 0,x 3 1,x 11 0,x 11 1,1-x 11 3,x 13 0,x 13 2,x 13 3-1,
    x 28 3-1,x 28 4,x 56 3-1,x 56 4,x 56 5,
    w 57,x 57 0,x 57 3-1,x 57 4,x 57 5⟩

/-- Sharing of the middle block 2,3,4 is a property of the formal
equations. The fourth resident on face 30 has population I. -/
theorem Witness.middle {g : Gains} {w : ℕ → ℝ} {x : ℕ → State}
    (h : Witness g w x) :
    x 30 2 = x 28 2 ∧ x 30 3 = x 28 3 ∧ x 30 4 = x 28 4 ∧
      x 30 1 = (data g w x).I := by
  obtain ⟨e280,_,e282,e283,e284,e285⟩ := h.f28
  obtain ⟨e300,e301,e302,e303,e304,e305⟩ := h.f30
  have block (v : State) (h0 : v 0 = 0) (h5 : v 5 = 0)
      (h2 : z2 g v = 0) (h3 : z3 g v = 0) (h4 : z4 g v = 0) :
      v 2 = 1+g.d-g.f*(v 3-1) ∧ v 4 = 1+g.k+g.j*(v 3-1) ∧
      (1+g.h*g.f+g.i*g.j)*(v 3-1) = g.g+g.h*g.d+g.m-g.i*g.k := by
    have y : v 2 = 1+g.d-g.f*(v 3-1) := by
      rw [z2,h0] at h2
      linarith only [h2]
    have z : v 4 = 1+g.k+g.j*(v 3-1) := by
      rw [z4,h5] at h4
      linarith only [h4]
    rw [z3,h0,y,z,h5] at h3
    exact ⟨y,z,by linarith only [h3]⟩
  obtain ⟨a2,a4,a3⟩ := block (x 28) e280 e285 e282 e283 e284
  obtain ⟨b2,b4,b3⟩ := block (x 30) e300 e305 e302 e303 e304
  have same3 : x 30 3 = x 28 3 := by
    have det : 0 < 1+g.h*g.f+g.i*g.j :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg h.good.h h.good.f)) (mul_nonneg h.good.i h.good.j)
    apply mul_left_cancel₀ det.ne'
    linarith only [a3,b3]
  have same4 : x 30 4 = x 28 4 := by rw [b4,same3,a4]
  refine ⟨by rw [b2,same3,a2],same3,same4,?_⟩
  rw [z1,e300,same3,same4,e305] at e301
  dsimp only [Nine1844.Data.I,Nine1844.Data.R,data]
  linarith only [e301]

theorem Witness.law {g : Gains} {w : ℕ → ℝ} {x : ℕ → State}
    (h : Witness g w x) : Nine1844.Law (data g w x) := by
  obtain ⟨e30,e31,e32,e33,e34,e35⟩ := h.f3
  obtain ⟨e70,e71,e72,e73,e74,e75⟩ := h.f7
  obtain ⟨e110,e111,e112,e113,e114,e115⟩ := h.f11
  obtain ⟨e130,e131,e132,e133,e134,e135⟩ := h.f13
  obtain ⟨e280,e281,e282,e283,e284,e285⟩ := h.f28
  obtain ⟨e560,e561,e562,e563,e564,e565⟩ := h.f56
  obtain ⟨e580,e581,e582,e583,e584,e585⟩ := h.f58
  obtain ⟨e300,e301,e302,e303,e304,e305⟩ := h.f30
  obtain ⟨e570,e571,e572,e573,e574,e575⟩ := h.f57
  obtain ⟨_,mid3,mid4,midI⟩ := h.middle
  have u7 : x 7 0 = x 3 0 := by
    have pos := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.good.a h.good.c)
    apply mul_left_cancel₀ pos.ne'
    rw [z0,e33,e35] at e30
    rw [z0,e73,e75] at e70
    rw [z1,e33,e34,e35] at e31
    rw [z1,e73,e74,e75] at e71
    linarith only [e30,e70,congrArg (fun t => g.a*t) e31,
      congrArg (fun t => g.a*t) e71]
  have a7 : x 7 2 = 1 + g.f + g.d * (1 - x 3 0) := by
    rw [z2,u7,e73] at e72
    linarith only [e72]
  have x4 : x 28 4 = 1 + g.k + g.j * (x 28 3 - 1) := by
    rw [z4,e285] at e284
    linarith only [e284]
  have f56 : x 56 5 - 1 = g.l * (x 56 4 - 1) := by
    rw [z5] at e565
    linarith only [e565]
  have f58 : x 58 5 - 1 = g.l * (x 58 4 - 1) := by
    rw [z5] at e585
    linarith only [e585]
  have w56 : (1+g.k*g.l)*(x 56 4 - 1) = g.j * (x 56 3 - 1) := by
    rw [z4,f56] at e564
    linarith only [e564]
  have w58 : (1+g.k*g.l)*(x 58 4 - 1) = g.j * (x 58 3 - 1) := by
    rw [z4,f58] at e584
    linarith only [e584]
  have fz : x 56 3 - 1 = g.g - g.h - g.i * (x 56 4 - 1) - g.m * (x 56 5 - 1) := by
    rw [z3,e560,e562] at e563
    linarith only [e563]
  have fz' : x 58 3 - 1 = g.g - g.h - g.i * (x 58 4 - 1) - g.m * (x 58 5 - 1) := by
    rw [z3,e580,e582] at e583
    linarith only [e583]
  have tail : x 58 4 = x 56 4 := by
    have pos : 0 < 1 + g.k*g.l + g.j*g.i + g.j*g.m*g.l :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.good.k h.good.l))
        (mul_nonneg h.good.j h.good.i)) (mul_nonneg (mul_nonneg h.good.j h.good.m) h.good.l)
    apply mul_left_cancel₀ pos.ne'
    rw [fz,f56] at w56
    rw [fz',f58] at w58
    linarith only [w56,w58]
  have v58 : x 58 5 = x 56 5 := by
    rw [tail] at f58
    linarith only [f56,f58]
  have z58 : x 58 3 = x 56 3 := by
    rw [tail,v58] at fz'
    linarith only [fz,fz']
  have it58 : x 58 1 = 1 + g.c + g.p * (x 56 3 - 1) +
      g.q * (x 56 4 - 1) + g.t * (x 56 5 - 1) := by
    rw [z1,e580,z58,tail,v58] at e581
    linarith only [e581]
  have f57 : x 57 5 - 1 = g.l * (x 57 4 - 1) := by
    rw [z5] at e575
    linarith only [e575]
  have w57 : (1+g.k*g.l)*(x 57 4 - 1) = g.j * (x 57 3 - 1) := by
    rw [z4,f57] at e574
    linarith only [e574]
  refine ⟨h.good.a,h.good.b,h.good.ell,h.good.c,h.good.p,h.good.q,h.good.t,h.good.d,
    h.good.f,h.good.g,h.good.h,h.good.i,h.good.m,h.good.j,h.good.k,h.good.l,
    h.nn 3,h.nn 7,h.nn 11,h.nn 13,h.nn 28,h.nn 30,h.nn 56,h.nn 58,h.nn 57,
    ?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,w56,f56,fz,
    ?_,w57,f57,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · dsimp only [Nine1844.Data.gamma,data]
    linarith only [h.mass]
  · intro hit
    exact ⟨h.present 3 0 hit (by decide +kernel),h.present 3 1 hit (by decide +kernel)⟩
  · intro hit
    refine ⟨h.present 11 0 hit (by decide +kernel),h.present 11 1 hit (by decide +kernel),?_⟩
    dsimp only [data]
    linarith only [h.present 11 3 hit (by decide +kernel)]
  · intro hit
    exact ⟨h.present 13 0 hit (by decide +kernel),h.present 13 2 hit (by decide +kernel)⟩
  · intro hit
    dsimp only [Nine1844.Data.gamma,data] at hit
    dsimp only [data]
    rcases lt_or_ge 0 (w 28) with live|off
    · exact ⟨by linarith only [h.present 28 3 live (by decide +kernel)],
        h.present 28 4 live (by decide +kernel)⟩
    · have live : 0 < w 30 := by linarith only [hit,off]
      rw [← mid3,← mid4]
      exact ⟨by linarith only [h.present 30 3 live (by decide +kernel)],
        h.present 30 4 live (by decide +kernel)⟩
  · intro hit
    exact h.present 57 0 hit (by decide +kernel)
  · dsimp only [data]
    rw [z0,e33,e35] at e30
    linarith only [e30]
  · dsimp only [Nine1844.Data.R,data]
    rw [z1,e33,e34,e35] at e31
    linarith only [e31]
  · dsimp only [data]
    rw [z0,e115] at e110
    linarith only [e110]
  · dsimp only [Nine1844.Data.R,data]
    rw [z1,e114,e115] at e111
    linarith only [e111]
  · dsimp only [Nine1844.Data.theta1,data]
    rw [z3,e112,e114,e115] at e113
    linarith only [e113]
  · dsimp only [data]
    rw [z0,e131,e135] at e130
    linarith only [e130]
  · dsimp only [data]
    rw [z2] at e132
    linarith only [e132]
  · dsimp only [Nine1844.Data.L,Nine1844.Data.Q,data]
    rw [z3,e134,e135] at e133
    rw [z2] at e132
    linarith only [e133,congrArg (fun t => g.h*t) e132]
  · dsimp only [Nine1844.Data.D2,Nine1844.Data.L,Nine1844.Data.Q,data]
    rw [z3,e280,e285,x4] at e283
    rw [z2,e280] at e282
    linarith only [e283,congrArg (fun t => g.h*t) e282]
  · dsimp only [data]
    rw [z0,e571] at e570
    linarith only [e570]
  · dsimp only [data]
    rw [z3,e572] at e573
    linarith only [e573]
  · have m := h.mean 0
    dsimp only [Nine1844.Data.I,Nine1844.Data.R,data] at midI
    simp only [r0,e30,e70,e110,e130,e570] at m
    simp only [z0,e280,e281,e285,e300,midI,mid3,e305,e560,e561,e580,z58,v58,it58] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Nine1844.Data.K,Nine1844.Data.omega,Nine1844.Data.IT,Nine1844.Data.H,
      Nine1844.Data.I,Nine1844.Data.R,data]
    ring
  · have m := h.mean 1
    simp only [r1,e31,e71,e111,e301,e581] at m
    simp only [z1,e131,e134,e135,e280,e281,e285,e560,e561,e571] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Nine1844.Data.I,Nine1844.Data.IT,Nine1844.Data.I2,Nine1844.Data.F,Nine1844.Data.R,data]
    ring
  · have m := h.mean 2
    simp only [r2,e72,e132,e282,e302] at m
    simp only [z2,e32,e33,e112,e560,e562,e580,e582,z58,e572] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Nine1844.Data.A,Nine1844.Data.A1,Nine1844.Data.M,Nine1844.Data.M2,
      Nine1844.Data.theta,Nine1844.Data.theta1,Nine1844.Data.omega,data]
    ring
  · have m := h.mean 3
    simp only [r3,e113,e133,e283,e303,e563,e583,e573] at m
    simp only [z3,e32,e33,e34,e35,e73,e74,e75,u7,a7] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Nine1844.Data.E,Nine1844.Data.A,Nine1844.Data.Bv,Nine1844.Data.theta,data]
    ring
  · have m := h.mean 4
    simp only [r4,e284,e304,e564,e584,e574] at m
    simp only [z4,e33,e34,e35,e73,e74,e75,e114,e115,e134,e135] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Nine1844.Data.G,Nine1844.Data.C,Nine1844.Data.C1,data]
    ring
  · have m := h.mean 5
    simp only [r5,e565,e585,e575] at m
    simp only [z5,e34,e35,e74,e75,e114,e115,e134,e135,e285,mid4,e305,x4] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Nine1844.Data.J,Nine1844.Data.D,Nine1844.Data.gamma,data]
    ring

open Lean Elab Command in
run_cmd do
  for decl in #[``Witness.middle, ``Witness.law] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioNine1844Resident
