import Maths.SixSpeciesClassification.Hybrid.Opt1745Facts
import Maths.SixSpeciesClassification.Hybrid.Opt1745Faces

/-! Derive the sign comparisons and compensation from the actual face equations. -/
namespace Maths.SixSpeciesClassification.Hybrid.Opt1745
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Params} {w : ℕ → ℝ} {x : ℕ → Pop}

def Reversal (p : Params) : Prop :=
  ∀ d : Pop, (∃ i, d i ≠ 0) → ∃ i, 0 < d i * p.G d i

theorem Faces.missing_gain (h : Faces p w x) (rev : Reversal p)
    (proper : ∀ m ∈ masks, ∃ i : Fin 6, m.testBit i.val = false)
    (m : ℕ) (hm : m ∈ masks) :
    ∃ i : Fin 6, m.testBit i.val = false ∧ 0 < p.G (x m) i := by
  obtain ⟨j,hj⟩ := proper m hm
  have nz : x m j ≠ 0 := by rw [h.absent m hm j hj]; exact one_ne_zero
  obtain ⟨i,hg⟩ := rev (x m) ⟨j,nz⟩
  cases hb : m.testBit i.val with
  | false =>
    rw [h.absent m hm i hb,one_mul] at hg
    exact ⟨i,hb,hg⟩
  | true =>
    rw [h.resident m hm i hb,mul_zero] at hg
    exact False.elim (lt_irrefl _ hg)

theorem Faces.comparison (h : Faces p w x) (rev : Reversal p)
    (m n : ℕ) (hm : m ∈ masks) (hn : n ∈ masks)
    (diff : ∃ i : Fin 6, m.testBit i.val ≠ n.testBit i.val)
    (wm : 0 < w m) (wn : 0 < w n) :
    (∃ i : Fin 6, m.testBit i.val = false ∧ n.testBit i.val = true ∧ 0 < p.G (x m) i) ∨
    (∃ i : Fin 6, n.testBit i.val = false ∧ m.testBit i.val = true ∧ 0 < p.G (x n) i) := by
  obtain ⟨j,hj⟩ := diff
  have nz : x m j - x n j ≠ 0 := by
    cases a : m.testBit j.val <;> cases b : n.testBit j.val
    · exact False.elim (hj (a.trans b.symm))
    · exact sub_ne_zero.mpr ((h.feasible n hn wn j b).trans_eq (h.absent m hm j a).symm).ne'
    · exact sub_ne_zero.mpr ((h.feasible m hm wm j a).trans_eq (h.absent n hn j b).symm).ne
    · exact False.elim (hj (a.trans b.symm))
  obtain ⟨i,hi⟩ := rev (fun i => x m i - x n i) ⟨j,nz⟩
  rw [p.diff_rate] at hi
  cases a : m.testBit i.val <;> cases b : n.testBit i.val
  · rw [h.absent m hm i a,h.absent n hn i b,sub_self,zero_mul] at hi
    exact False.elim (lt_irrefl _ hi)
  · rw [h.absent m hm i a,h.resident n hn i b,sub_zero] at hi
    exact .inl ⟨i,a,b,pos_of_mul_pos_right hi (sub_nonneg.mpr (h.feasible n hn wn i b).le)⟩
  · rw [h.resident m hm i a,h.absent n hn i b,zero_sub] at hi
    have hpos : 0 < (1 - x m i) * p.G (x n) i := by
      linarith only [hi]
    exact .inr ⟨i,b,a,pos_of_mul_pos_right hpos (sub_nonneg.mpr (h.feasible m hm wm i a).le)⟩
  · rw [h.resident m hm i a,h.resident n hn i b,sub_self,mul_zero] at hi
    exact False.elim (lt_irrefl _ hi)


private theorem positive_total (f : ℕ → ℝ)
    (nn : ∀ m ∈ masks, 0 ≤ f m) (m : ℕ) (hm : m ∈ masks) (hp : 0 < f m) :
    0 < total f := by
  have h22 := nn 22 (by decide +kernel)
  have h23 := nn 23 (by decide +kernel)
  have h28 := nn 28 (by decide +kernel)
  have h29 := nn 29 (by decide +kernel)
  have h35 := nn 35 (by decide +kernel)
  have h38 := nn 38 (by decide +kernel)
  have h56 := nn 56 (by decide +kernel)
  have h58 := nn 58 (by decide +kernel)
  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hm
  unfold total
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith

theorem Faces.loss (h : Faces p w x) :
    ∀ m ∈ masks, ∀ i : Fin 6, m.testBit i.val = false → 0 < w m → 0 < p.G (x m) i →
    ∃ n ∈ masks, n.testBit i.val = false ∧ 0 < w n ∧ p.G (x n) i < 0 := by
  intro m hm i _ wm g
  by_contra no
  have nn : ∀ n ∈ masks, 0 ≤ w n * p.G (x n) i := by
    intro n hn
    rcases (h.nn n hn).eq_or_lt with e | pos
    · rw [← e,zero_mul]
    apply mul_nonneg pos.le
    cases z : n.testBit i.val with
    | false => exact le_of_not_gt fun bad => no ⟨n,hn,z,pos,bad⟩
    | true => exact (h.resident n hn i z).symm.le
  exact (h.mean i).not_gt (positive_total (fun n => w n * p.G (x n) i) nn m hm (mul_pos wm g))

theorem Faces.rules (h : Faces p w x) (rev : Reversal p) :
    SignRules w (fun m => p.G (x m)) := by
  refine ⟨?_,fun m hm _ => h.missing_gain rev sign_masks_checked.2.2.1 m hm,
    fun m hm n hn ne => h.comparison rev m n hm hn (sign_masks_checked.2.2.2 m hm n hn ne),h.loss⟩
  by_contra empty
  have le (m : ℕ) (hm : m ∈ masks) : w m ≤ 0 :=
    not_lt.mp fun hit => empty ⟨m,hm,hit⟩
  have pos := h.mass
  unfold total at pos
  linarith only [pos,le 22 (by decide +kernel),
    le 23 (by decide +kernel),
    le 28 (by decide +kernel),
    le 29 (by decide +kernel),
    le 35 (by decide +kernel),
    le 38 (by decide +kernel),
    le 56 (by decide +kernel),
    le 58 (by decide +kernel)]

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.missing_gain, ``Faces.comparison, ``Faces.loss, ``Faces.rules] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Opt1745
