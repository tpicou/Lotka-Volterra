import Maths.SixSpeciesClassification.Hybrid.Opt740Faces

/-! Balancing a restricted sum on 18, 22, 49 and 50 with part of mask 52 at point 740. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt740
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Homogeneous form of the restricted weight inequality. No normalization
of the restricted weights is required. -/
theorem Params.restricted (p : Params) (z : Pop) (high : 0 < z 3)
    (h0 : 0 ≤ p.G z 0) (h1 : p.G z 1 = 0) (h2 : p.G z 2 ≤ 0)
    (h3 : p.G z 3 ≤ 0) (h4 : 0 ≤ p.G z 4) (h5 : p.G z 5 ≤ 0) : False := by
  change 0 ≤ z 0 - p.a02*z 2 - p.a04*z 4 at h0
  change z 1 + p.a14*z 4 = 0 at h1
  change z 2 + p.a20*z 0 - p.a21*z 1 + p.a24*z 4 + p.a25*z 5 ≤ 0 at h2
  change z 3 - p.a35*z 5 ≤ 0 at h3
  change 0 ≤ z 4 - p.a41*z 1 - p.a43*z 3 - p.a45*z 5 at h4
  change z 5 - p.a52*z 2 + p.a53*z 3 + p.a54*z 4 ≤ 0 at h5
  have pos5 : 0 < z 5 := pos_of_mul_pos_right (high.trans_le (sub_nonpos.mp h3)) p.h35
  have n4 : 0 ≤ z 4 := by
    apply nonneg_of_mul_nonneg_right _ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.h41 p.h14))
    linarith only [h4,congrArg (fun v => p.a41*v) h1, mul_nonneg p.h43 high.le,mul_nonneg p.h45 pos5.le]
  have n1 : z 1 ≤ 0 := by linarith only [h1,mul_nonneg p.h14 n4]
  have pos2 : 0 < z 2 := by
    apply pos_of_mul_pos_right _ p.h52
    linarith only [h5,pos5,mul_nonneg p.h53 high.le,mul_nonneg p.h54 n4]
  have n0 : 0 ≤ z 0 := by
    linarith only [h0,mul_nonneg p.h02 pos2.le,mul_nonneg p.h04 n4]
  linarith only [h2,pos2,mul_nonneg p.h20 n0,mul_nonpos_of_nonneg_of_nonpos p.h21 n1,
    mul_nonneg p.h24 n4,mul_nonneg p.h25 pos5.le]

private def part (w : ℕ → ℝ) (x : ℕ → Pop) (i : Fin 6) :=
  w 18*x 18 i + w 22*x 22 i + w 49*x 49 i + w 50*x 50 i

private theorem sum_four (p : Params) (w : ℕ → ℝ) (x : ℕ → Pop) (i : Fin 6) :
    p.G (part w x) i = w 18*p.G (x 18) i + w 22*p.G (x 22) i +
      w 49*p.G (x 49) i + w 50*p.G (x 50) i := by
  have cases6 : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
  rcases cases6 i with rfl|rfl|rfl|rfl|rfl|rfl
  · change p.g0 (part w x) = w 18*p.g0 (x 18) + w 22*p.g0 (x 22) +
      w 49*p.g0 (x 49) + w 50*p.g0 (x 50)
    unfold Params.g0 part
    ring
  · change p.g1 (part w x) = w 18*p.g1 (x 18) + w 22*p.g1 (x 22) +
      w 49*p.g1 (x 49) + w 50*p.g1 (x 50)
    unfold Params.g1 part
    ring
  · change p.g2 (part w x) = w 18*p.g2 (x 18) + w 22*p.g2 (x 22) +
      w 49*p.g2 (x 49) + w 50*p.g2 (x 50)
    unfold Params.g2 part
    ring
  · change p.g3 (part w x) = w 18*p.g3 (x 18) + w 22*p.g3 (x 22) +
      w 49*p.g3 (x 49) + w 50*p.g3 (x 50)
    unfold Params.g3 part
    ring
  · change p.g4 (part w x) = w 18*p.g4 (x 18) + w 22*p.g4 (x 22) +
      w 49*p.g4 (x 49) + w 50*p.g4 (x 50)
    unfold Params.g4 part
    ring
  · change p.g5 (part w x) = w 18*p.g5 (x 18) + w 22*p.g5 (x 22) +
      w 49*p.g5 (x 49) + w 50*p.g5 (x 50)
    unfold Params.g5 part
    ring

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

/-- Add exactly the mass needed from 52 to cancel species 1.
The vector need not be normalized. No division or strict sign on an
off-diagonal coefficient is needed. -/
theorem Faces.block (h : Faces p w x) (hit : 0 < w 49)
    (a : 0 < w 18 → 0 < p.G (x 18) 0)
    (b : 0 < w 22 → 0 < p.G (x 22) 0)
    (c : 0 < w 49 → 0 < p.G (x 49) 1)
    (d : 0 < w 50 → 0 < p.G (x 50) 0)
    (e : 0 < w 40 → 0 < p.G (x 40) 2)
    (f : 0 < w 42 → 0 < p.G (x 42) 2)
    (g : 0 < w 56 → 0 < p.G (x 56) 2)
    (hit52 : 0 < w 52)
    (k0 : 0 < w 52 → 0 < p.G (x 52) 0)
    (k : 0 < w 52 → 0 < p.G (x 52) 3)
    (i40 : 0 < w 40 → 0 < p.G (x 40) 1)
    (i56 : 0 < w 56 → 0 < p.G (x 56) 1) : False := by
  have wt (m : ℕ) (hm : m ∈ masks) (i : Fin 6) (pos : 0 < w m → 0 < p.G (x m) i) :
      0 ≤ w m * p.G (x m) i := by
    rcases (h.nn m hm).eq_or_lt with z|t
    · rw [← z,zero_mul]
    · exact mul_nonneg t.le (pos t).le
  have res (m : ℕ) (hm : m ∈ masks) (i : Fin 6) (on : m.testBit i.val = true) :
      w m * p.G (x m) i = 0 := by rw [h.resident m hm i on,mul_zero]
  let u := part w x
  let a1 := p.G u 1
  let b1 := -p.G (x 52) 1
  have ha : 0 < a1 := by
    unfold a1 u
    rw [sum_four,res 18 (by decide +kernel) 1 rfl,res 22 (by decide +kernel) 1 rfl,
      res 50 (by decide +kernel) 1 rfl,zero_add,zero_add,add_zero]
    exact mul_pos hit (c hit)
  have bound : a1 ≤ b1 * w 52 := by
    have m := h.mean 1
    unfold total at m
    unfold a1 u b1
    rw [sum_four]
    linarith only [m, wt 40 (by decide +kernel) 1 i40, res 42 (by decide +kernel) 1 rfl,
      wt 56 (by decide +kernel) 1 i56]
  have hb := pos_of_mul_pos_left (ha.trans_le bound) hit52.le
  let z : Pop := fun j => b1 * u j - (-a1) * x 52 j
  have mix (i : Fin 6) : p.G z i = b1*p.G u i + a1*p.G (x 52) i := by
    rw [show z = fun j => b1*u j - (-a1)*x 52 j from rfl,
      p.diff_rate (fun j => b1*u j) (fun j => (-a1)*x 52 j) i,p.scale,p.scale]
    ring
  have outside (i : Fin 6)
      (nn : 0 ≤ w 40*p.G (x 40) i + w 42*p.G (x 42) i + w 56*p.G (x 56) i)
      (last : 0 ≤ p.G (x 52) i) : p.G z i ≤ 0 := by
    have hi := h.mean i
    unfold total at hi
    rw [mix]
    unfold u
    rw [sum_four]
    linarith only [mul_le_mul_of_nonneg_left hi hb.le, mul_nonneg hb.le nn,
      mul_le_mul_of_nonneg_right bound last]
  apply p.restricted z
  · have hu : 0 < u 3 := by
      unfold u
      rw [part,h.absent 18 (by decide +kernel) 3 rfl,h.absent 22 (by decide +kernel) 3 rfl,
        h.absent 49 (by decide +kernel) 3 rfl,h.absent 50 (by decide +kernel) 3 rfl]
      simp only [mul_one]
      linarith only [hit,h.nn 18 (by decide +kernel),h.nn 22 (by decide +kernel),h.nn 50 (by decide +kernel)]
    unfold z
    rw [h.absent 52 (by decide +kernel) 3 rfl,mul_one,sub_neg_eq_add]
    exact add_pos (mul_pos hb hu) ha
  · rw [mix]
    apply add_nonneg (mul_nonneg hb.le _) (mul_nonneg ha.le (k0 hit52).le)
    unfold u
    rw [sum_four,res 49 (by decide +kernel) 0 rfl,add_zero]
    exact add_nonneg (add_nonneg (wt 18 (by decide +kernel) 0 a) (wt 22 (by decide +kernel) 0 b))
      (wt 50 (by decide +kernel) 0 d)
  · rw [mix]
    unfold a1 b1
    ring
  · apply outside
    · exact add_nonneg (add_nonneg (wt 40 (by decide +kernel) 2 e) (wt 42 (by decide +kernel) 2 f))
        (wt 56 (by decide +kernel) 2 g)
    · exact (h.resident 52 (by decide +kernel) 2 rfl).ge
  · apply outside
    · rw [res 40 (by decide +kernel) 3 rfl,res 42 (by decide +kernel) 3 rfl,
        res 56 (by decide +kernel) 3 rfl,zero_add,zero_add]
    · exact (k hit52).le
  · rw [mix]
    unfold u
    rw [sum_four,res 18 (by decide +kernel) 4 rfl,res 22 (by decide +kernel) 4 rfl,
      res 49 (by decide +kernel) 4 rfl,res 50 (by decide +kernel) 4 rfl,
      h.resident 52 (by decide +kernel) 4 rfl]
    simp
  · apply outside
    · rw [res 40 (by decide +kernel) 5 rfl,res 42 (by decide +kernel) 5 rfl,
        res 56 (by decide +kernel) 5 rfl,zero_add,zero_add]
    · exact (h.resident 52 (by decide +kernel) 5 rfl).ge

open Lean Elab Command in
run_cmd do
  for decl in #[``Params.restricted, ``Faces.block] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt740
