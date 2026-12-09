import Maths.LotkaVolterraObstructions.HardFaceCore
import Maths.LotkaVolterraObstructions.RelayLimits
import Maths.LotkaVolterraObstructions.Semiflow

/-! The difficult connecting face: complete convergence of actual solutions,
including the relay coordinates, to the fourth node. -/
namespace RelayChain.HardFace
open Family Set Filter Topology

theorem tends_to_E {m : ℕ} {x : ℝ → State m} (hx : Solution x) (h₀ : Interior (x 0)) :
    Tendsto x atTop (𝓝 (node m 3)) := by
  obtain ⟨h₁,h₂⟩ := core_convergence hx h₀
  have h₃ : Tendsto (fun t => x t (.inl 2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (interior_forward hx h₀ ht).1.symm
  have hz (i : Fin m) : 0 < x 0 (.inr i) := h₀.2 _ (by simp)
  have h₄ := (fourth_extinction hx h₀).2.1
  have h₅ := fifth_limit hx hz (h₀.2 _ (by simp only [ne_eq, Sum.inl.injEq]; decide))
    (by norm_num) (by norm_num) h₂
  apply tendsto_pi_nhds.mpr
  intro i
  cases i with
  | inl j =>
    fin_cases j <;> norm_num [node, lift, nodeCore] at * <;> assumption
  | inr j =>
    have h := entry_limit hx hz (by norm_num) h₂ j.succ
    convert h using 1 <;> simp [entry, node, lift, nodeCore, Fin.val_succ]

/-- From just an initial point of the face: take the actual globally constructed
positive-time solution and prove its forward limit and the rate of extinction. -/
theorem from_initial {m : ℕ} (z : State m) (hz : Interior z) :
    ∃ x : ℝ → State m, x 0 = z ∧ Solution x ∧
      Tendsto x atTop (𝓝 (node m 3)) ∧
      (∃ C > (0:ℝ), ∀ t ≥ 0, x t (.inl 3) ≤ C*Real.exp (-23*t)) ∧
      (∀ y : ℝ → State m, y 0 = z → Solution y → ∀ t ≥ 0, y t = x t) := by
  obtain ⟨x,hzero,hx,_,hu⟩ := global_solution z (interior_nonnegative hz)
  have h₀ : Interior (x 0) := hzero ▸ hz
  exact ⟨x,hzero,hx,tends_to_E hx h₀,(fourth_extinction hx h₀).1,hu⟩

end RelayChain.HardFace
#print axioms RelayChain.HardFace.from_initial
