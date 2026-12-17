import Maths.SixSpeciesClassification.Hybrid.Joint60Support

/-! C to A inhibition. All off-diagonal magnitudes may vanish independently.
The four rows represent S, L and the two conditional means. -/
namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false

abbrev Pop := Species → ℝ

structure Parameters where
  r : Pop
  a : ℝ
  b : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  m : ℝ
  n : ℝ
  o : ℝ
  p : ℝ
  t : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hd : 0 ≤ d
  he : 0 ≤ e
  hf : 0 ≤ f
  hg : 0 ≤ g
  hh : 0 ≤ h
  hj : 0 ≤ j
  hk : 0 ≤ k
  hl : 0 ≤ l
  hm : 0 ≤ m
  hn : 0 ≤ n
  ho : 0 ≤ o
  hp : 0 ≤ p
  ht : 0 ≤ t

def rate (p : Parameters) (x : Pop) : Pop
  | A => p.r A - x A - p.a * x C - p.b * x E
  | B => p.r B - x B + p.d * x F
  | C => p.r C + p.e * x B - x C + p.f * x E + p.g * x F
  | D => p.r D + p.p * x A - p.h * x C - x D
  | E => p.r E + p.j * x A + p.k * x D + p.o * x B + p.t * x F - x E
  | F => p.r F - p.l * x B - p.m * x C + p.n * x D - x F

structure Cycle (p : Parameters) (s l u z : Pop) : Prop where
  sB : 0 < s B
  sC : s C = 0
  sE : s E = 0
  sa : rate p s A = 0
  sb : rate p s B = 0
  sc : rate p s C ≤ 0
  sd : rate p s D = 0
  se : 0 < rate p s E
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
  uf : rate p u F ≤ 0
  zB : 0 < z B
  za : rate p z A ≤ 0
  zb : rate p z B = 0
  zc : 0 < rate p z C
  zd : rate p z D ≤ 0
  zC : z C ≤ u C
  cap : z D + p.h * z C ≤ p.h * u C

structure Mass (p : Parameters) (s l u z : Pop) (ws wl wu wz : ℝ) : Prop where
  ps : 0 < ws
  pl : 0 < wl
  pu : 0 < wu
  pz : 0 < wz
  me : ws * rate p s E ≤ wl * (-rate p l E)
  mb : wl * rate p l B ≤ wu * (-rate p u B)
  md : wu * rate p u D ≤ wz * (-rate p z D)
  mc : wz * rate p z C ≤ ws * (-rate p s C)

theorem param_gap (p : Parameters) :
    0 ≤ (p.h + p.p * p.a) * (1 + p.j * p.b) - p.j * p.a * (p.p * p.b) := by
  have h := add_nonneg (add_nonneg p.hh (mul_nonneg p.hp p.ha))
    (mul_nonneg p.hh (mul_nonneg p.hj p.hb))
  linarith only [h]

open Lean Elab Command in
run_cmd do
  for decl in #[``param_gap] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
