import Maths.LotkaVolterraObstructions.HardEndpoint
import Maths.LotkaVolterraObstructions.ThreeCore

/-! Forward limits of every coordinate of every connecting face, at all lengths. -/
namespace RelayChain.FaceEndpoints
open Family ThreeCore Set Filter Topology

private theorem zero_limit {m : ℕ} {x : ℝ → State m} {s : Finset (Species m)}
    (hx : Solution x) (hz : OnFace (x 0) s) {i : Species m} (hi : i ∈ s) :
    Tendsto (fun t => x t i) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using
    ((onFace_forward hx hz ht).1 i hi).symm

private theorem unit_limit {m : ℕ} {x : ℝ → State m} {s : Finset (Species m)}
    (hx : Solution x) (hz : OnFace (x 0) s) (fourth : .inl 3 ∉ s) (fifth : .inl 4 ∈ s) :
    Tendsto (fun t => x t (.inl 3)) atTop (𝓝 1) := by
  apply logistic_tendsto (a := fun _ => 1) zero_lt_one
    (fun t ht => (onFace_forward hx hz ht).2 _ fourth) tendsto_const_nhds
  intro t ht
  have h := hasDerivAt_pi.mp (hx t ht) (.inl 3)
  have h₅ := (onFace_forward hx hz ht).1 _ fifth
  simpa [field, rate, coreRates, h₅] using h

private theorem assemble {m : ℕ} {x : ℝ → State m} (hx : Solution x) (s : Fin 4)
    (hz : ∀ i : Fin m, 0 < x 0 (.inr i)) (hc : CoreLimits x (node m s))
    (h₄ : Tendsto (fun t => x t (.inl 3)) atTop (𝓝 (node m s (.inl 3))))
    (h₅ : Tendsto (fun t => x t (.inl 4)) atTop (𝓝 (node m s (.inl 4)))) :
    Tendsto x atTop (𝓝 (node m s)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i with
  | inl j =>
    fin_cases j
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2
    · exact h₄
    · exact h₅
  | inr j =>
    have h := entry_limit hx hz (node_nonnegative m s (.inl 1)) hc.2.1 j.succ
    convert h using 1 <;> simp [entry, node, lift, Fin.val_succ]

theorem tends_to_B {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hz : OnFace (x 0) (abAbsent m)) : Tendsto x atTop (𝓝 (node m 1)) :=
  assemble hx 1 (fun i => hz.2 _ (by simp [abAbsent])) (easyAB hx hz)
    (unit_limit hx hz (by simp [abAbsent]) (by simp [abAbsent]))
    (zero_limit hx hz (by simp [abAbsent]))

theorem tends_to_C {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hz : OnFace (x 0) (bcAbsent m)) : Tendsto x atTop (𝓝 (node m 2)) :=
  assemble hx 2 (fun i => hz.2 _ (by simp [bcAbsent])) (easyBC hx hz)
    (unit_limit hx hz (by simp [bcAbsent]) (by simp [bcAbsent]))
    (zero_limit hx hz (by simp [bcAbsent]))

theorem tends_to_A {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hz : OnFace (x 0) (eaAbsent m)) : Tendsto x atTop (𝓝 (node m 0)) := by
  have hcore := easyEA hx hz
  have hpos (i : Fin m) := hz.2 (.inr i) (by simp [eaAbsent])
  have h₂ : Tendsto (fun t => x t (.inl 1)) atTop (𝓝 0) := hcore.2.1
  exact assemble hx 0 hpos hcore (zero_limit hx hz (by simp [eaAbsent]))
    (fifth_extinct hx hpos (fun t ht => onFace_nonnegative (onFace_forward hx hz ht) _) le_rfl
      (by norm_num) h₂)

/-- Index the open faces by their source node A, B, C, E. -/
def OnConnectingFace {m : ℕ} (s : Fin 4) (z : State m) : Prop :=
  ![OnFace z (abAbsent m), OnFace z (bcAbsent m), HardFace.Interior z, OnFace z (eaAbsent m)] s

theorem forward_endpoint {m : ℕ} (s : Fin 4) {x : ℝ → State m} (hx : Solution x)
    (h₀ : OnConnectingFace s (x 0)) : Tendsto x atTop (𝓝 (node m (s+1))) := by
  fin_cases s
  · exact tends_to_B hx h₀
  · exact tends_to_C hx h₀
  · exact HardFace.tends_to_E hx h₀
  · exact tends_to_A hx h₀

/-- The initial point is the only input to this endpoint theorem. The global
trajectory, its uniqueness and its limit at the next node are conclusions. -/
theorem from_initial {m : ℕ} (s : Fin 4) (z : State m) (hz : OnConnectingFace s z) :
    ∃ x : ℝ → State m, x 0 = z ∧ Solution x ∧ Tendsto x atTop (𝓝 (node m (s+1))) ∧
      ∀ y : ℝ → State m, y 0 = z → Solution y → ∀ t ≥ 0, y t = x t := by
  have hn : 0 ≤ z := by
    fin_cases s
    · exact onFace_nonnegative (s := abAbsent m) hz
    · exact onFace_nonnegative (s := bcAbsent m) hz
    · exact HardFace.interior_nonnegative hz
    · exact onFace_nonnegative (s := eaAbsent m) hz
  obtain ⟨x,hzero,hx,_,hu⟩ := global_solution z hn
  exact ⟨x,hzero,hx,forward_endpoint s hx (hzero ▸ hz),hu⟩

end RelayChain.FaceEndpoints

#print axioms RelayChain.FaceEndpoints.from_initial
