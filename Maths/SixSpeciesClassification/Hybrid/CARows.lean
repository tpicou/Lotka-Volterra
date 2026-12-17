import Maths.SixSpeciesClassification.Hybrid.CALaw

/-! Only occupied rows carry conditions. The U row is either ACE or ACEF.
The H row is ABEF, BEF or BDEF. A positive D population on H requires
the companion J. V and J may carry zero weight independently. -/
namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

structure VRow (p : Parameters) (v : Pop) : Prop where
  B0 : v B = 0
  Cpos : 0 < v C
  Dnonneg : 0 ≤ v D
  Epos : 0 < v E
  ra : rate p v A = 0
  rb : rate p v B ≤ 0
  rc : rate p v C = 0
  rd : rate p v D = 0
  re : rate p v E = 0

structure JRow (p : Parameters) (j : Pop) : Prop where
  A0 : j A = 0
  Bpos : 0 < j B
  D0 : j D = 0
  rb : rate p j B = 0
  rc : rate p j C = 0
  rd : rate p j D ≤ 0
  re : rate p j E = 0
  rf : rate p j F = 0

structure Occupation (p : Parameters) (s l u v h j : Pop)
    (ws wl wu wv wh wj : ℝ) : Prop where
  ps : 0 < ws
  pl : 0 < wl
  pu : 0 < wu
  pv : 0 ≤ wv
  ph : 0 < wh
  pj : 0 ≤ wj
  sB : 0 < s B
  sC : s C = 0
  sE : s E = 0
  sa : rate p s A = 0
  sb : rate p s B = 0
  sc : rate p s C ≤ 0
  sd : rate p s D = 0
  se : 0 < rate p s E
  sf : rate p s F = 0
  lB : l B = 0
  lC : 0 < l C
  lE : l E = 0
  la : rate p l A = 0
  lb : 0 < rate p l B
  lc : rate p l C = 0
  ld : rate p l D = 0
  le : rate p l E ≤ 0
  lf : rate p l F = 0
  uB : u B = 0
  uC : 0 < u C
  uD : 0 ≤ u D
  uE : 0 < u E
  ua : rate p u A = 0
  ub : rate p u B ≤ 0
  uc : rate p u C = 0
  ud : 0 < rate p u D
  ue : rate p u E = 0
  vrow : 0 < wv → VRow p v
  hB : 0 < h B
  hC : h C = 0
  hD : h D = 0 ∨ (h A = 0 ∧ rate p h D = 0 ∧ 0 < wj)
  hb : rate p h B = 0
  hc : 0 < rate p h C
  hd : rate p h D ≤ 0
  he : rate p h E = 0
  hf : rate p h F = 0
  jrow : 0 < wj → JRow p j
  mean (i : Species) : ws * rate p s i + wl * rate p l i +
    wu * rate p u i + wv * rate p v i + wh * rate p h i + wj * rate p j i ≤ 0

def blend (a b : ℝ) (x y : Pop) : Pop := fun i => (a * x i + b * y i) / (a + b)

theorem blend_pop {a b : ℝ} {x y : Pop} (d : 0 < a + b) (i : Species) :
    (a + b) * blend a b x y i = a * x i + b * y i := by
  exact mul_div_cancel₀ _ d.ne'

theorem blend_rate {a b : ℝ} {x y : Pop} (d : 0 < a + b) (p : Parameters)
    (i : Species) : (a + b) * rate p (blend a b x y) i =
      a * rate p x i + b * rate p y i := by
  have e (i : Species) (c : ℝ) :
      (a+b) * (c * blend a b x y i) = c * (a * x i + b * y i) := by
    rw [mul_left_comm, blend_pop d]
  cases i <;> simp only [rate, mul_sub, mul_add, e, blend_pop d] <;> ring

open Lean Elab Command in
run_cmd do
  for decl in #[``blend_pop, ``blend_rate] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
