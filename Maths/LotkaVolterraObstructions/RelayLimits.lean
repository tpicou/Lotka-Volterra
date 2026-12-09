import Maths.LotkaVolterraObstructions.FamilyFlow
import Maths.LotkaVolterraObstructions.LogisticLimit

/-! Downstream limits along the full relay chain, derived from the original
equations for each relay. The virtual entry at length zero is included. -/
namespace RelayChain.Family
open Filter Topology

theorem entry_limit {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hz : ∀ i : Fin m, 0 < x 0 (.inr i)) {a : ℝ} (ha : 0 ≤ a)
    (h₂ : Tendsto (fun t => x t (.inl 1)) atTop (𝓝 a)) (j : Fin (m+1)) :
    Tendsto (fun t => entry (x t) j) atTop (𝓝 ((j.val : ℝ)+12*a)) := by
  induction j using Fin.induction with
  | zero => simpa [entry] using h₂.const_mul 12
  | succ i ih =>
    have e : Tendsto (fun t => 1 + entry (x t) i.castSucc) atTop
        (𝓝 (1+((i.val : ℝ)+12*a))) := by simpa using ih.const_add 1
    have hy : ∀ t ≥ 0, 0 < x t (.inr i) :=
      fun t ht => (support hx (.inr i) ht).2.mpr (hz i)
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (fun s => x s (.inr i))
        (x t (.inr i) * ((1 + entry (x t) i.castSucc)-x t (.inr i))) t :=
      hasDerivAt_pi.mp (hx t ht) (.inr i)
    have h := logistic_tendsto (by positivity) hy e hd
    simpa [entry, Fin.val_succ, add_assoc, add_comm, add_left_comm] using h

theorem fifth_limit {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hz : ∀ i : Fin m, 0 < x 0 (.inr i)) (hp : 0 < x 0 (.inl 4))
    {a : ℝ} (ha : 0 ≤ a) (hfeedback : 0 < 12*a-2)
    (h₂ : Tendsto (fun t => x t (.inl 1)) atTop (𝓝 a)) :
    Tendsto (fun t => x t (.inl 4)) atTop (𝓝 (12*a-2)) := by
  have h := (entry_limit hx hz ha h₂ (Fin.last m)).sub_const ((m:ℝ)+2)
  have hinput : Tendsto (fun t => entry (x t) (Fin.last m) - ((m:ℝ)+2)) atTop (𝓝 (12*a-2)) := by
    convert h using 1
    simp [Fin.val_last]
  apply logistic_tendsto hfeedback (fun t ht => (support hx (.inl 4) ht).2.mpr hp) hinput
  intro t ht
  exact hasDerivAt_pi.mp (hx t ht) (.inl 4)

theorem fifth_extinct {m : ℕ} {x : ℝ → State m} (hx : Solution x)
    (hz : ∀ i : Fin m, 0 < x 0 (.inr i)) (hp : ∀ t ≥ 0, 0 ≤ x t (.inl 4))
    {a : ℝ} (ha : 0 ≤ a) (hfeedback : 12*a-2 < 0)
    (h₂ : Tendsto (fun t => x t (.inl 1)) atTop (𝓝 a)) :
    Tendsto (fun t => x t (.inl 4)) atTop (𝓝 0) := by
  have h := (entry_limit hx hz ha h₂ (Fin.last m)).sub_const ((m:ℝ)+2)
  have hinput : Tendsto (fun t => entry (x t) (Fin.last m) - ((m:ℝ)+2)) atTop (𝓝 (12*a-2)) := by
    convert h using 1
    simp [Fin.val_last]
  apply logistic_extinct hfeedback hp hinput
  intro t ht
  exact hasDerivAt_pi.mp (hx t ht) (.inl 4)

end RelayChain.Family

#print axioms RelayChain.Family.entry_limit
#print axioms RelayChain.Family.fifth_limit
