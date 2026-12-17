import Maths.SixSpeciesClassification.Hybrid.FilteredPool
import Maths.SixSpeciesClassification.Hybrid.FilteredSigns

/-! Recover all sign inputs from the normalized six-species face data.
The comparison at mask 39 uses the reduced system. The positive
principal-minor input is used only through sign reversal in Pool. -/
namespace Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

open Maths.SixSpeciesClassification.Hybrid.FilteredSigns
variable {p : System} {ms : List ℕ} {w : ℕ → ℝ} {x : ℕ → Pop}

theorem System.diff_rate (p : System) (a b : Pop) (i : Fin 6) :
    p.G (fun j => a j - b j) i = p.G a i - p.G b i := by
  have cases6 : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide +kernel
  rcases cases6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · change p.G0 (fun j => a j - b j) = p.G0 a - p.G0 b
    unfold G0
    ring
  · change p.G1 (fun j => a j - b j) = p.G1 a - p.G1 b
    unfold G1
    ring
  · change p.G2 (fun j => a j - b j) = p.G2 a - p.G2 b
    unfold G2
    ring
  · change p.G3 (fun j => a j - b j) = p.G3 a - p.G3 b
    unfold G3
    ring
  · change p.G4 (fun j => a j - b j) = p.G4 a - p.G4 b
    unfold G4
    ring
  · change p.G5 (fun j => a j - b j) = p.G5 a - p.G5 b
    unfold G5
    ring

/-- The two common resident equations give a nonnegative deficit at
species 5. Eliminating species 2 leaves the coefficient c - k q ≥ 0. -/
theorem Pool.bound39 (h : Pool p ms w x) (hm : 39 ∈ ms) : 1 ≤ p.G (x 39) 4 := by
  have r0 : p.G0 (x 39) = 0 := h.resident 39 hm 0 rfl
  have r1 : p.G1 (x 39) = 0 := h.resident 39 hm 1 rfl
  have r2 : p.G2 (x 39) = 0 := h.resident 39 hm 2 rfl
  have a3 := h.absent 39 hm 3 rfl
  have a4 := h.absent 39 hm 4 rfl
  have r5 : p.G5 (x 39) = 0 := h.resident 39 hm 5 rfl
  have h5 : 0 ≤ x 39 5 := by
    rw [System.G1,a4] at r1
    rw [System.G5,a3] at r5
    have pos : 0 < 1+p.r*p.g := add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.r0 p.g0)
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [r5,congrArg (fun t => p.r*t) r1,mul_nonneg p.r0 p.f0,p.s0]
  have c0 : p.reduced.R0 (x 39) = 0 := by
    apply mul_left_cancel₀ p.scale_pos.ne'
    rw [p.row0 r2,r0,mul_zero]
  change 1 ≤ p.G4 (x 39)
  rw [← p.row4 r2,Coeff.R4,a3,a4]
  unfold Coeff.R0 at c0
  linarith only [p.reduced.b0,mul_nonneg p.reduced.C0 h5,
    congrArg (fun t => p.reduced.k*t) c0]

theorem Pool.missing_gain (h : Pool p ms w x)
    (proper : ∀ m ∈ ms, ∃ i : Fin 6, m.testBit i.val = false)
    (m : ℕ) (hm : m ∈ ms) :
    ∃ i : Fin 6, m.testBit i.val = false ∧ 0 < p.G (x m) i := by
  obtain ⟨j,hj⟩ := proper m hm
  have nz : x m j ≠ 0 := by rw [h.absent m hm j hj]; exact one_ne_zero
  obtain ⟨i,hg⟩ := h.reversal (x m) ⟨j,nz⟩
  cases hb : m.testBit i.val with
  | false =>
    rw [h.absent m hm i hb,one_mul] at hg
    exact ⟨i,hb,hg⟩
  | true =>
    rw [h.resident m hm i hb,mul_zero] at hg
    exact False.elim (lt_irrefl _ hg)

theorem Pool.comparison (h : Pool p ms w x)
    (m n : ℕ) (hm : m ∈ ms) (hn : n ∈ ms)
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
  obtain ⟨i,hi⟩ := h.reversal (fun i => x m i - x n i) ⟨j,nz⟩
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

theorem Pool.makeRules (h : Pool p ms w x) (hm : 39 ∈ ms)
    (proper : ∀ m ∈ ms, ∃ i : Fin 6, m.testBit i.val = false)
    (separate : ∀ m ∈ ms, ∀ n ∈ ms, m ≠ n → ∃ i : Fin 6, m.testBit i.val ≠ n.testBit i.val) :
    SignRules ms w (fun m => p.G (x m)) :=
  ⟨h.occupied,fun m a _ => h.missing_gain proper m a,
    fun m a n b ne => h.comparison m n a b (separate m a n b ne),
    fun _ => lt_of_lt_of_le one_pos (h.bound39 hm),h.loss⟩

theorem Pool.signs1706 (h : Pool p masks1706 w x) (_hp : p.Host1706) :
    Signs p1706 w (fun m => p.G (x m)) :=
  Maths.SixSpeciesClassification.Hybrid.FilteredSigns.signs1706 (h.makeRules (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem Pool.signs1723 (h : Pool p masks1723 w x) (_hp : p.Host1723) :
    Signs p1723 w (fun m => p.G (x m)) :=
  Maths.SixSpeciesClassification.Hybrid.FilteredSigns.signs1723 (h.makeRules (by decide +kernel) (by decide +kernel) (by decide +kernel))

open Lean Elab Command in
run_cmd do
  for decl in #[``System.diff_rate, ``Pool.bound39, ``Pool.missing_gain, ``Pool.comparison, ``Pool.makeRules, ``Pool.signs1706, ``Pool.signs1723] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.FilteredPentagon
