import Maths.SixSpeciesClassification.Hybrid.EightRows

/-! Derive the scalar law from formal resident equations.
Masks 6 and 22 share their coordinate 2, masks 48 and 49 share
coordinate 5. Both facts follow by cancellation of a strictly
positive coefficient and need no lower bound on any weight. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioEightResident
open Maths.Counterexample

noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 10000

def data (g : Gains) (w : ℕ → ℝ) (x : ℕ → State) : Eight.Data :=
  ⟨g.u,g.e,g.f,g.a,g.b,g.i,g.k,g.l,g.t,g.m,g.h,g.n,g.s,g.p,
   w 6,w 22,w 38,w 37,w 44,w 48,w 49,w 52,
   x 6 2,x 38 2,x 37 2,x 44 2,x 52 2,
   x 38 5,x 37 5,x 44 5,x 48 5,x 52 5⟩

/-- Row means in common coordinates, with exact cancellations of the
resident contributions for the last three inequalities. -/
theorem Witness.law {g : Gains} {w : ℕ → ℝ} {x : ℕ → State}
    (h : Witness g w x) : Eight.Law (data g w x) := by
  obtain ⟨e60,e61,e62,e63,e64,e65⟩ := h.f6
  obtain ⟨e220,e221,e222,e223,e224,e225⟩ := h.f22
  obtain ⟨e380,e381,e382,e383,e384,e385⟩ := h.f38
  obtain ⟨e370,e371,e372,e373,e374,e375⟩ := h.f37
  obtain ⟨e440,e441,e442,e443,e444,e445⟩ := h.f44
  obtain ⟨e480,e481,e482,e483,e484,e485⟩ := h.f48
  obtain ⟨e490,e491,e492,e493,e494,e495⟩ := h.f49
  obtain ⟨e520,e521,e522,e523,e524,e525⟩ := h.f52
  have y6 : x 6 1 = g.f*x 6 2 := sub_eq_zero.mp e61
  have y22 : x 22 1 = g.f*x 22 2 := sub_eq_zero.mp e221
  have y38 : x 38 1 = g.f*x 38 2 := sub_eq_zero.mp e381
  have t44 : x 44 3 = g.l*x 44 5 := sub_eq_zero.mp e443
  have a6 : (1+g.b*g.f)*x 6 2 = g.a-g.i-g.k := by
    rw [z2,e60,y6,e63,e65] at e62
    linarith only [e62]
  have a22 : (1+g.b*g.f)*x 22 2 = g.a-g.i-g.k := by
    rw [z2,e220,y22,e223,e225] at e222
    linarith only [e222]
  have x22 : x 22 2 = x 6 2 :=
    mul_left_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg h.good.b h.good.f)).ne' (a22.trans a6.symm)
  have h22 : x 22 4 = g.t*x 6 2-g.m := by
    rw [z4,x22,e225] at e224
    linarith only [e224]
  have a38 : (1+g.b*g.f)*x 38 2 = g.a-g.i-g.k*x 38 5 := by
    rw [z2,e380,y38,e383] at e382
    linarith only [e382]
  have v38 : x 38 5 = (g.n+g.h*g.f)*x 38 2 + g.p-g.s := by
    rw [z5,y38,e383,e384] at e385
    linarith only [e385]
  have j37 : x 37 0 = -g.u*x 37 2-g.e*x 37 5 := by
    rw [z0] at e370
    linarith only [e370]
  have b2 : (1+g.a*g.u)*x 37 2 = -g.b-g.i-(g.k+g.a*g.e)*x 37 5 := by
    rw [z2,j37,e371,e373] at e372
    linarith only [e372]
  have b5 : x 37 5 = g.n*x 37 2 + g.h+g.p-g.s := by
    rw [z5,e371,e373,e374] at e375
    linarith only [e375]
  have c2 : x 44 2 = g.a-g.b-(g.k+g.i*g.l)*x 44 5 := by
    rw [z2,e440,e441,t44] at e442
    linarith only [e442]
  have c5 : (1+g.s*g.l)*x 44 5 = g.n*x 44 2+g.h+g.p := by
    rw [z5,e441,t44,e444] at e445
    linarith only [e445]
  have h52 : x 52 4 = g.t*x 52 2-g.m*x 52 5 := by
    rw [z4] at e524
    linarith only [e524]
  have d2 : x 52 2 = g.a-g.b-g.i-g.k*x 52 5 := by
    rw [z2,e520,e521,e523] at e522
    linarith only [e522]
  have d5 : (1+g.p*g.m)*x 52 5 = (g.n+g.p*g.t)*x 52 2+g.h-g.s := by
    rw [z5,e521,e523,h52] at e525
    linarith only [e525]
  have h48 : x 48 4 = g.t-g.m*x 48 5 := by
    rw [z4,e482] at e484
    linarith only [e484]
  have h49 : x 49 4 = g.t-g.m*x 49 5 := by
    rw [z4,e492] at e494
    linarith only [e494]
  have pair : (1+g.p*g.m)*x 48 5 = g.n+g.p*g.t+g.h-g.s := by
    rw [z5,e481,e482,e483,h48] at e485
    linarith only [e485]
  have pair49 : (1+g.p*g.m)*x 49 5 = g.n+g.p*g.t+g.h-g.s := by
    rw [z5,e491,e492,e493,h49] at e495
    linarith only [e495]
  have v49 : x 49 5 = x 48 5 :=
    mul_left_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg h.good.p h.good.m)).ne' (pair49.trans pair.symm)
  have j49 : x 49 0 = -g.u-g.e*x 48 5 := by
    rw [z0,e492,v49] at e490
    linarith only [e490]
  refine ⟨h.good.u,h.good.e,h.good.f,h.good.a,h.good.b,h.good.i,h.good.k,h.good.l,h.good.t,h.good.m,h.good.h,h.good.n,h.good.s,h.good.p,
    h.nn 6,h.nn 22,h.nn 38,h.nn 37,h.nn 44,h.nn 48,h.nn 49,h.nn 52,
    ?_,a6,a38,v38,b2,b5,c2,c5,d2,d5,pair,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [Eight.Data.wN,Eight.Data.wA,Eight.Data.wD,Eight.Data.wP,data]
    linarith only [h.mass]
  · have m := h.mean 0
    simp only [r0] at m
    simp only [z0,e60,e65,e220,x22,e225,e380,j37,e440,e480,e482,j49,e492,v49,e520] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.J,Eight.Data.X,Eight.Data.V,Eight.Data.wA,Eight.Data.JD,Eight.Data.XA,Eight.Data.XN,Eight.Data.VA,Eight.Data.VN,Eight.Data.XD,Eight.Data.VD,Eight.Data.wP,data]
    ring
  · have m := h.mean 1
    simp only [r1] at m
    simp only [z1,y6,y22,x22,y38,e371,e441,e481,e482,e491,e492,e521] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.Y,Eight.Data.X,Eight.Data.wN,Eight.Data.XA,Eight.Data.XN,Eight.Data.wD,Eight.Data.XD,Eight.Data.wP,data]
    ring
  · have m := h.mean 2
    simp only [r2] at m
    simp only [z2,e60,y6,e63,e65,e220,y22,x22,e223,e225,e380,y38,e383,j37,e371,e373,e440,e441,t44,e480,e481,e482,e483,j49,e491,e492,e493,v49,e520,e521,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.J,Eight.Data.Y,Eight.Data.X,Eight.Data.T,Eight.Data.V,Eight.Data.wA,Eight.Data.JD,Eight.Data.XA,Eight.Data.XN,Eight.Data.VA,Eight.Data.VN,Eight.Data.XD,Eight.Data.VD,Eight.Data.wP,Eight.Data.wN,Eight.Data.wD,data]
    ring
  · have m := h.mean 3
    simp only [r3] at m
    simp only [z3,e63,e65,e223,e225,e383,e373,t44,e483,e493,v49,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.T,Eight.Data.V,Eight.Data.wA,Eight.Data.wD,Eight.Data.VA,Eight.Data.VN,Eight.Data.VD,Eight.Data.wP,data]
    ring
  · have m := h.mean 4
    simp only [r4] at m
    simp only [z4,e64,e65,x22,h22,e225,e384,e374,e444,e482,h48,e492,h49,v49,h52] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.H,Eight.Data.X,Eight.Data.V,Eight.Data.HA,Eight.Data.HD,Eight.Data.XA,Eight.Data.XN,Eight.Data.VA,Eight.Data.VN,Eight.Data.XD,Eight.Data.VD,Eight.Data.wP,data]
    ring
  · have m := h.mean 5
    simp only [r5] at m
    simp only [z5,y6,e63,e64,e65,y22,x22,e223,h22,e225,y38,e383,e384,e371,e373,e374,e441,t44,e444,e481,e482,e483,h48,e491,e492,e493,h49,v49,e521,e523,h52] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.V,Eight.Data.Y,Eight.Data.X,Eight.Data.T,Eight.Data.H,Eight.Data.wA,Eight.Data.wN,Eight.Data.wD,Eight.Data.HA,Eight.Data.HD,Eight.Data.XA,Eight.Data.XN,Eight.Data.VA,Eight.Data.VN,Eight.Data.XD,Eight.Data.VD,Eight.Data.wP,data]
    ring
  · have m := h.mean 5
    simp only [r5,e375,e445,e485,e495,e525] at m
    simp only [z5,y6,e63,e64,e65,y22,x22,e223,h22,e225,y38,e383,e384] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.VA,Eight.Data.XA,Eight.Data.wA,Eight.Data.HA,data]
    ring
  · have m := h.mean 2
    simp only [r2,e62,e222,e382,e372,e442] at m
    simp only [z2,e480,e481,e482,e483,j49,e491,e492,e493,v49,e520,e521,e523] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.JD,Eight.Data.wD,Eight.Data.XD,Eight.Data.VD,Eight.Data.wP,data]
    ring
  · have m := h.mean 2
    simp only [r2,e62,e222,e382,e372,e442,e522] at m
    simp only [z2,e480,e481,e482,e483,j49,e491,e492,e493,v49] at m
    refine le_of_eq_of_le ?_ m
    dsimp only [Eight.Data.wP,data]
    ring

theorem not_saturated_of_excludes (exclude : ∀ {d : Eight.Data}, Eight.Law d → False)
    (pt : Point) {B : Interaction} {r : State}
    (diag : ∀ i, B i i < 0) (fit : WallOptional.Fits (key pt) B)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (w : Face → ℝ) (nn : ∀ S, 0 ≤ w S) (total : ∑ S, w S = 1)
    (support : ∀ S, 0 < w S → S ∈ group pt) :
    ¬ ∀ i, (∑ S, w S * rate B r S i) ≤ 0 := by
  intro mean
  obtain ⟨q,hq,eq⟩ := equilibrium
  obtain ⟨g,v,x,h⟩ := normalized pt diag fit principal hq eq w nn total support mean
  exact exclude h.law

open Lean Elab Command in
run_cmd do
  for decl in #[``Witness.law, ``not_saturated_of_excludes] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioEightResident
