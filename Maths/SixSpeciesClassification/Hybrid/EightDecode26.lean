import Maths.SixSpeciesClassification.Hybrid.EightRows26

/-! Derive the scalar law from formal resident equations.
Masks 6 and 22 share their coordinate 2, masks 48 and 49 share
coordinate 5. Both facts follow by cancellation of a strictly
positive coefficient and need no lower bound on any weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioFive26Resident
open Maths.Counterexample

noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 10000

def data (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : EightShared.Data :=
  ⟨g.u,g.e,g.d,g.f,g.r,g.j,g.a,g.b,g.i,g.k,g.l,g.g,g.t,g.q,g.m,g.h,g.n,g.s,g.p,
   w 6,w 22,w 38,w 37,w 44,w 48,w 49,w 52,
   x 6 2,x 38 2,x 37 2,x 44 2,x 52 2,
   x 38 5,x 37 5,x 44 5,x 48 5,x 52 5⟩

/-- Row means in common coordinates, with exact cancellations of the
resident contributions for sum5, sum2 and pair2. The final four
upper bounds use feasibility only when the relevant face is occupied. -/
theorem Witness.law {g : Gains} {w : ℕ → ℝ} {x : ℕ → State}
    (h : Witness g w x) : EightShared.Law (data g w x) := by
  obtain ⟨e60,e61,e62,e63,e64,e65⟩ := h.f6
  obtain ⟨e220,e221,e222,e223,e224,e225⟩ := h.f22
  obtain ⟨e380,e381,e382,e383,e384,e385⟩ := h.f38
  obtain ⟨e370,e371,e372,e373,e374,e375⟩ := h.f37
  obtain ⟨e440,e441,e442,e443,e444,e445⟩ := h.f44
  obtain ⟨e480,e481,e482,e483,e484,e485⟩ := h.f48
  obtain ⟨e490,e491,e492,e493,e494,e495⟩ := h.f49
  obtain ⟨e520,e521,e522,e523,e524,e525⟩ := h.f52
  have y6 : x 6 1 = g.f*x 6 2 + g.r + g.j := by
    rw [z1,e63,e65] at e61
    linarith only [e61]
  have y22 : x 22 1 = g.f*x 22 2 + g.r + g.j := by
    rw [z1,e223,e225] at e221
    linarith only [e221]
  have y38 : x 38 1 = g.f*x 38 2 + g.r + g.j*x 38 5 := by
    rw [z1,e383] at e381
    linarith only [e381]
  have t44 : x 44 3 = g.g+g.l*x 44 5 := by
    rw [z3,e440] at e443
    linarith only [e443]
  have a6 : (1+g.b*g.f)*x 6 2 = g.a-g.b*g.r-g.i-(g.k+g.b*g.j) := by
    rw [z2,e60,y6,e63,e65] at e62
    linarith only [e62]
  have a22 : (1+g.b*g.f)*x 22 2 = g.a-g.b*g.r-g.i-(g.k+g.b*g.j) := by
    rw [z2,e220,y22,e223,e225] at e222
    linarith only [e222]
  have x22 : x 22 2 = x 6 2 :=
    mul_left_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg h.good.b h.good.f)).ne' (a22.trans a6.symm)
  have h22 : x 22 4 = (g.t+g.q*g.f)*x 6 2-g.m := by
    rw [z4,y22,x22,e225] at e224
    rcases h.good.rh with ⟨hr,hj⟩ | ⟨_,hq⟩
    · rw [hr,hj] at e224
      linarith only [e224]
    · rw [hq] at e224 ⊢
      linarith only [e224]
  have a38 : (1+g.b*g.f)*x 38 2 = g.a-g.b*g.r-g.i-(g.k+g.b*g.j)*x 38 5 := by
    rw [z2,e380,y38,e383] at e382
    linarith only [e382]
  have v38 : x 38 5 = (g.n+g.h*g.f)*x 38 2 + g.p-g.s := by
    rw [z5,y38,e383,e384] at e385
    rcases h.good.rh with ⟨hr,hj⟩ | ⟨hh,_⟩
    · rw [hr,hj] at e385
      linarith only [e385]
    · rw [hh] at e385 ⊢
      linarith only [e385]
  have j37 : x 37 0 = -g.u*x 37 2-g.e*x 37 5-g.d := by
    rw [z0,e373] at e370
    linarith only [e370]
  have b2 : (1+g.a*g.u)*x 37 2 = -g.b-g.i-g.a*g.d-(g.k+g.a*g.e)*x 37 5 := by
    rw [z2,j37,e371,e373] at e372
    linarith only [e372]
  have b5 : x 37 5 = g.n*x 37 2 + g.h+g.p-g.s := by
    rw [z5,e371,e373,e374] at e375
    linarith only [e375]
  have c2 : x 44 2 = g.a-g.b-g.i*(g.g+g.l*x 44 5)-g.k*x 44 5 := by
    rw [z2,e440,e441,t44] at e442
    linarith only [e442]
  have c5 : x 44 5+g.s*(g.g+g.l*x 44 5) = g.n*x 44 2+g.h+g.p := by
    rw [z5,e441,t44,e444] at e445
    linarith only [e445]
  have h52 : x 52 4 = g.t*x 52 2+g.q-g.m*x 52 5 := by
    rw [z4,e521] at e524
    linarith only [e524]
  have d2 : x 52 2 = g.a-g.b-g.i-g.k*x 52 5 := by
    rw [z2,e520,e521,e523] at e522
    linarith only [e522]
  have d5 : (1+g.p*g.m)*x 52 5 = (g.n+g.p*g.t)*x 52 2+g.h+g.p*g.q-g.s := by
    rw [z5,e521,e523,h52] at e525
    linarith only [e525]
  have h48 : x 48 4 = g.t+g.q-g.m*x 48 5 := by
    rw [z4,e481,e482] at e484
    linarith only [e484]
  have h49 : x 49 4 = g.t+g.q-g.m*x 49 5 := by
    rw [z4,e491,e492] at e494
    linarith only [e494]
  have pair : (1+g.p*g.m)*x 48 5 = g.n+g.p*g.t+g.h+g.p*g.q-g.s := by
    rw [z5,e481,e482,e483,h48] at e485
    linarith only [e485]
  have pair49 : (1+g.p*g.m)*x 49 5 = g.n+g.p*g.t+g.h+g.p*g.q-g.s := by
    rw [z5,e491,e492,e493,h49] at e495
    linarith only [e495]
  have v49 : x 49 5 = x 48 5 :=
    mul_left_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg h.good.p h.good.m)).ne' (pair49.trans pair.symm)
  have j49 : x 49 0 = -g.u-g.e*x 48 5-g.d := by
    rw [z0,e492,e493,v49] at e490
    linarith only [e490]
  have bound (m : ℕ) (i : Species) (live : 0 < w m → x m i < 1) :
      w m * x m i ≤ w m := by
    rcases (h.nn m).eq_or_lt with zero | pos
    · rw [← zero,zero_mul]
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (live pos).le pos.le
  refine ⟨h.good.u,h.good.e,h.good.d,h.good.f,h.good.r,h.good.j,h.good.a,h.good.b,h.good.i,h.good.k,h.good.l,h.good.g_nonneg,h.good.t,h.good.q,h.good.m,h.good.h,h.good.n,h.good.s,h.good.p,
    h.good.rh,h.good.js,h.good.ge,
    h.nn 6,h.nn 22,h.nn 38,h.nn 37,h.nn 44,h.nn 48,h.nn 49,h.nn 52,
    ?_,a6,a38,v38,b2,b5,c2,c5,d2,d5,pair,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [EightShared.Data.wN,EightShared.Data.wA,EightShared.Data.wD,EightShared.Data.wP,data]
    linarith only [h.mass]
  · have m := h.mean 0
    simp only [r0] at m
    simp only [z0,e60,e63,e65,e220,x22,e223,e225,e380,e383,j37,e373,e440,t44,e480,e482,e483,j49,e492,e493,v49,e520,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.J,EightShared.Data.X,EightShared.Data.V,EightShared.Data.T,EightShared.Data.wA,EightShared.Data.JD,EightShared.Data.XA,EightShared.Data.XN,EightShared.Data.VA,EightShared.Data.VN,EightShared.Data.wD,EightShared.Data.TC,EightShared.Data.XD,EightShared.Data.VD,EightShared.Data.wP,data]
    ring
  · have m := h.mean 1
    simp only [r1] at m
    simp only [z1,y6,e63,e65,y22,x22,e223,e225,y38,e383,e371,e373,e441,t44,e481,e482,e483,e491,e492,e493,v49,e521,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.Y,EightShared.Data.X,EightShared.Data.T,EightShared.Data.V,EightShared.Data.XA,EightShared.Data.wA,EightShared.Data.VA,EightShared.Data.wN,EightShared.Data.XN,EightShared.Data.wD,EightShared.Data.TC,EightShared.Data.VN,EightShared.Data.XD,EightShared.Data.wP,EightShared.Data.VD,data]
    ring
  · have m := h.mean 2
    simp only [r2] at m
    simp only [z2,e60,y6,e63,e65,e220,y22,x22,e223,e225,e380,y38,e383,j37,e371,e373,e440,e441,t44,e480,e481,e482,e483,j49,e491,e492,e493,v49,e520,e521,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.J,EightShared.Data.Y,EightShared.Data.X,EightShared.Data.T,EightShared.Data.V,EightShared.Data.wA,EightShared.Data.JD,EightShared.Data.XA,EightShared.Data.VA,EightShared.Data.wN,EightShared.Data.XN,EightShared.Data.wD,EightShared.Data.TC,EightShared.Data.VN,EightShared.Data.XD,EightShared.Data.wP,EightShared.Data.VD,data]
    ring
  · have m := h.mean 3
    simp only [r3] at m
    simp only [z3,e60,e63,e65,e220,e223,e225,e380,e383,j37,e373,e440,t44,e480,e483,j49,e493,v49,e520,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.T,EightShared.Data.V,EightShared.Data.J,EightShared.Data.wA,EightShared.Data.wD,EightShared.Data.TC,EightShared.Data.VA,EightShared.Data.VN,EightShared.Data.JD,EightShared.Data.wP,EightShared.Data.VD,data]
    ring
  · have m := h.mean 4
    simp only [r4] at m
    simp only [z4,y6,e64,e65,y22,x22,h22,e225,y38,e384,e371,e374,e441,e444,e481,e482,h48,e491,e492,h49,v49,e521,h52] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.H,EightShared.Data.X,EightShared.Data.Y,EightShared.Data.V,EightShared.Data.HA,EightShared.Data.HD,EightShared.Data.XA,EightShared.Data.XN,EightShared.Data.wA,EightShared.Data.VA,EightShared.Data.wN,EightShared.Data.VN,EightShared.Data.XD,EightShared.Data.wD,EightShared.Data.VD,EightShared.Data.wP,data]
    ring
  · have m := h.mean 5
    simp only [r5] at m
    simp only [z5,y6,e63,e64,e65,y22,x22,e223,h22,e225,y38,e383,e384,e371,e373,e374,e441,t44,e444,e481,e482,e483,h48,e491,e492,e493,h49,v49,e521,e523,h52] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.V,EightShared.Data.Y,EightShared.Data.X,EightShared.Data.T,EightShared.Data.H,EightShared.Data.VA,EightShared.Data.VN,EightShared.Data.XA,EightShared.Data.wA,EightShared.Data.wN,EightShared.Data.XN,EightShared.Data.wD,EightShared.Data.TC,EightShared.Data.HA,EightShared.Data.HD,EightShared.Data.VD,EightShared.Data.XD,EightShared.Data.wP,data]
    ring
  · have m := h.mean 5
    simp only [r5,e375,e445,e485,e495,e525] at m
    simp only [z5,y6,e63,e64,e65,y22,x22,e223,h22,e225,y38,e383,e384] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.VA,EightShared.Data.XA,EightShared.Data.wA,EightShared.Data.HA,data]
    rcases h.good.rh with ⟨hr,hj⟩ | ⟨hh,_⟩
    · rw [hr,hj]
      ring
    · rw [hh]
      ring
  · have m := h.mean 2
    simp only [r2,e62,e222,e382,e372,e442] at m
    simp only [z2,e480,e481,e482,e483,j49,e491,e492,e493,v49,e520,e521,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.JD,EightShared.Data.wD,EightShared.Data.XD,EightShared.Data.VD,EightShared.Data.wP,data]
    ring
  · have m := h.mean 2
    simp only [r2,e62,e222,e382,e372,e442,e522] at m
    simp only [z2,e480,e481,e482,e483,j49,e491,e492,e493,v49] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [EightShared.Data.wP,data]
    ring
  · have l := bound 22 4 h.live22
    rw [h22] at l
    exact l
  · have l := bound 37 0 h.live37
    rw [j37] at l
    exact l
  · have l := bound 44 3 h.live44
    rw [t44] at l
    exact l
  · have l := bound 52 4 h.live52
    rw [h52] at l
    exact l

open Lean Elab Command in
run_cmd do
  for decl in #[``Witness.law] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioFive26Resident
