import Maths.SixSpeciesClassification.Hybrid.Eleven1896ResidentRows
import Maths.SixSpeciesClassification.Hybrid.Eleven1896Law

/-! The lower seven masks share species 3 and 4 and omit species 1.
Use two unnormalized deviations instead of equating their populations.
The upper pair 42 and 43 has the same populations at 1,3,5. The extra
weighted population on coordinate 0 enters rows 0 and 2 with opposite
signs after multiplying row 0 by the gain from 0 to 2. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioEleven1896Resident
open Maths.Counterexample

noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def data (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : Eleven1896.Data :=
  ⟨g.a,g.b,g.c,g.d,g.e,g.f,g.g,g.h,g.i,g.j,g.k,g.l,g.m,g.n,g.o,g.p,
    w 24 + w 25 + w 28 + w 29 + w 56 + w 57 + w 60,w 37,w 38,w 42 + w 43,
    w 25*x 25 0 + w 29*x 29 0 + w 57*x 57 0,
    w 28*x 28 2 + w 29*x 29 2 + w 60*x 60 2,
    w 24*(x 24 3-1) + w 25*(x 25 3-1) + w 28*(x 28 3-1) + w 29*(x 29 3-1) +
      w 56*(x 56 3-1) + w 57*(x 57 3-1) + w 60*(x 60 3-1),
    w 24 + w 25 + w 28 + w 29 +
      w 56*(1-x 56 5) + w 57*(1-x 57 5) + w 60*(1-x 60 5),
    w 43*x 43 0,x 37 0,x 37 2,x 37 5-1,x 38 2,x 38 5-1,x 42 3-1,x 42 5-1⟩

/-- The determinant of the common block on 1,3,5 is strictly positive.
Neither of the masks has to be occupied. -/
theorem Witness.shared {g : Gains} {w : ℕ → ℝ} {x : ℕ → State}
    (h : Witness g w x) :
    x 43 1 = x 42 1 ∧ x 43 3 = x 42 3 ∧ x 43 5 = x 42 5 ∧
    x 43 0 = (data g w x).A := by
  obtain ⟨_,e421,e422,e423,e424,e425⟩ := h.f42
  obtain ⟨e430,e431,e432,e433,e434,e435⟩ := h.f43
  have block (v : State) (a : z1 g v = 0) (b : v 2 = 0) (c : z3 g v = 0)
      (d : v 4 = 0) (e : z5 g v = 0) :
      v 1 = 1 + g.e*(v 5-1) ∧ v 3-1 = g.j-(g.i*g.e+g.k)*(v 5-1) ∧
      (1+g.m*g.e)*(v 5-1) = -g.n+g.o*(v 3-1)-g.p := by
    have a1 : v 1 = 1 + g.e*(v 5-1) := by
      rw [z1] at a
      linarith only [a]
    rw [z3,a1,d] at c
    rw [z5,a1,b,d] at e
    exact ⟨a1,by linarith only [c],by linarith only [e]⟩
  obtain ⟨a1,a3,a5⟩ := block (x 42) e421 e422 e423 e424 e425
  obtain ⟨b1,b3,b5⟩ := block (x 43) e431 e432 e433 e434 e435
  have same5 : x 43 5 = x 42 5 := by
    have det : 0 < 1+g.m*g.e + g.o*(g.i*g.e+g.k) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg h.good.m h.good.e))
        (mul_nonneg h.good.o (add_nonneg (mul_nonneg h.good.i h.good.e) h.good.k))
    apply mul_left_cancel₀ det.ne'
    rw [a3] at a5
    rw [b3] at b5
    linarith only [a5,b5]
  have same3 : x 43 3 = x 42 3 := by
    rw [same5] at b3
    linarith only [a3,b3]
  refine ⟨by rw [b1,same5,a1],same3,same5,?_⟩
  rw [z0,e432,same3,e434,same5] at e430
  dsimp only [Eleven1896.Data.A,data]
  linarith only [e430]

theorem Witness.law {g : Gains} {w : ℕ → ℝ} {x : ℕ → State}
    (h : Witness g w x) : Eleven1896.Law (data g w x) := by
  obtain ⟨e240,e241,e242,e243,e244,e245⟩ := h.f24
  obtain ⟨e250,e251,e252,e253,e254,e255⟩ := h.f25
  obtain ⟨e280,e281,e282,e283,e284,e285⟩ := h.f28
  obtain ⟨e290,e291,e292,e293,e294,e295⟩ := h.f29
  obtain ⟨e560,e561,e562,e563,e564,e565⟩ := h.f56
  obtain ⟨e570,e571,e572,e573,e574,e575⟩ := h.f57
  obtain ⟨e600,e601,e602,e603,e604,e605⟩ := h.f60
  obtain ⟨e370,e371,e372,e373,e374,e375⟩ := h.f37
  obtain ⟨e380,e381,e382,e383,e384,e385⟩ := h.f38
  obtain ⟨e420,e421,e422,e423,e424,e425⟩ := h.f42
  obtain ⟨e430,e431,e432,e433,e434,e435⟩ := h.f43
  obtain ⟨_,same3,same5,a43⟩ := h.shared
  have lower (v : State) (a : v 1 = 0) (c : z3 g v = 0) (d : z4 g v = 0) :
      (1+g.j*g.l)*(v 3-1) = g.i+g.k*(1-v 5) ∧ v 4-1 = g.l*(v 3-1) := by
    have tail : v 4-1 = g.l*(v 3-1) := by
      rw [z4] at d
      linarith only [d]
    rw [z3,a,tail] at c
    exact ⟨by linarith only [c],tail⟩
  have l24 := lower (x 24) e241 e243 e244
  have l25 := lower (x 25) e251 e253 e254
  have l28 := lower (x 28) e281 e283 e284
  have l29 := lower (x 29) e291 e293 e294
  have l56 := lower (x 56) e561 e563 e564
  have l57 := lower (x 57) e571 e573 e574
  have l60 := lower (x 60) e601 e603 e604
  have v38 : x 38 1 = 1 + g.e*(x 38 5-1) := by
    rw [z1] at e381
    linarith only [e381]
  have v42 : x 42 1 = 1 + g.e*(x 42 5-1) := by
    rw [z1] at e421
    linarith only [e421]
  have term (m : ℕ) (i : Species) (hi : label i ∈ slot m) : 0 ≤ w m * x m i := by
    rcases (h.nn m).eq_or_lt with eq | pos
    · rw [← eq,zero_mul]
    · exact (mul_pos pos (h.present m i pos hi)).le
  refine ⟨h.good.a,h.good.b,h.good.c,h.good.d,h.good.e,h.good.f,h.good.g,h.good.h,
    h.good.i,h.good.j,h.good.k,h.good.l,h.good.m,h.good.n,h.good.o,h.good.p,
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (h.nn 24) (h.nn 25)) (h.nn 28)) (h.nn 29)) (h.nn 56)) (h.nn 57)) (h.nn 60),
    h.nn 37,h.nn 38,add_nonneg (h.nn 42) (h.nn 43),?_,
    add_nonneg (add_nonneg (term 25 0 (by decide +kernel)) (term 29 0 (by decide +kernel)))
      (term 57 0 (by decide +kernel)),
    add_nonneg (add_nonneg (term 28 2 (by decide +kernel)) (term 29 2 (by decide +kernel)))
      (term 60 2 (by decide +kernel)),
    ?_,term 43 0 (by decide +kernel),?_,
    ?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [data]
    linarith only [h.mass]
  · dsimp only [data]
    linarith only [term 56 5 (by decide +kernel),term 57 5 (by decide +kernel),
      term 60 5 (by decide +kernel)]
  · dsimp only [data]
    rw [e245] at l24
    rw [e255] at l25
    rw [e285] at l28
    rw [e295] at l29
    linarith only [congrArg (fun t => w 24*t) l24.1,
      congrArg (fun t => w 25*t) l25.1,
      congrArg (fun t => w 28*t) l28.1,
      congrArg (fun t => w 29*t) l29.1,
      congrArg (fun t => w 56*t) l56.1,
      congrArg (fun t => w 57*t) l57.1,
      congrArg (fun t => w 60*t) l60.1]
  · dsimp only [data]
    rw [z0,e373,e374] at e370
    linarith only [e370]
  · dsimp only [data]
    rw [z2,e374] at e372
    linarith only [e372]
  · dsimp only [data]
    rw [z5,e371,e373,e374] at e375
    linarith only [e375]
  · dsimp only [data]
    rw [z2,e380,e384] at e382
    linarith only [e382]
  · dsimp only [data]
    rw [z5,v38,e383,e384] at e385
    linarith only [e385]
  · dsimp only [Eleven1896.Data.R,data]
    rw [z3,v42,e424] at e423
    linarith only [e423]
  · dsimp only [data]
    rw [z5,v42,e422,e424] at e425
    linarith only [e425]
  · intro hit
    exact h.present 37 2 hit (by decide +kernel)
  · intro hit
    dsimp only [data]
    constructor
    · rw [← v38]
      exact h.present 38 1 hit (by decide +kernel)
    · linarith only [h.present 38 5 hit (by decide +kernel)]
  · have m := h.mean 0
    simp only [r0,e370,e430] at m
    simp only [z0,e240,e242,e245,e252,e255,e280,e285,e295,e560,e562,e572,e600,
      l24.2,l25.2,l28.2,l29.2,l56.2,l57.2,l60.2,e380,e383,e384,e420,e422,e424] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eleven1896.Data.τ,Eleven1896.Data.U,Eleven1896.Data.A,data]
    dsimp only [Eleven1896.Data.A,data] at a43
    rw [a43]
    ring
  · have m := h.mean 1
    simp only [r1,e381,e421,e431] at m
    simp only [z1,e241,e245,e251,e255,e281,e285,e291,e295,e561,e571,e601,e371] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [data]
    ring
  · have m := h.mean 2
    simp only [r2,e372,e382] at m
    simp only [z2,e240,e242,e245,e252,e255,e280,e285,e295,e560,e562,e572,e600,
      l24.2,l25.2,l28.2,l29.2,l56.2,l57.2,l60.2,e420,e422,e424,e432,e434,same5] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eleven1896.Data.τ,Eleven1896.Data.B,data]
    ring
  · have m := h.mean 3
    simp only [r3,e243,e253,e283,e293,e563,e573,e603,e423,e433] at m
    simp only [z3,e371,e373,e374,v38,e383,e384] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eleven1896.Data.H,Eleven1896.Data.K,Eleven1896.Data.R,data]
    ring
  · have m := h.mean 4
    simp only [r4,e244,e254,e284,e294,e564,e574,e604] at m
    simp only [z4,e373,e374,e383,e384,e424,e434,same3] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [data]
    ring
  · have m := h.mean 5
    simp only [r5,e375,e385,e425,e435] at m
    simp only [z5,e241,e242,e245,e251,e252,e255,e281,e285,e291,e295,
      e561,e562,e571,e572,e601,l24.2,l25.2,l28.2,l29.2,l56.2,l57.2,l60.2] at m
    apply sub_nonpos.mp
    refine le_of_eq_of_le ?_ m
    dsimp only [Eleven1896.Data.τ,data]
    ring

open Lean Elab Command in
run_cmd do
  for decl in #[``Witness.shared, ``Witness.law] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioEleven1896Resident
