import Maths.LotkaVolterraObstructions.Family

/-! The physical boundary means on the protected part of the relay family.
All statements use the original rates, including at length zero. -/
namespace RelayChain.BoundarySupports
open Family

/-- The weighted growth of the four populations that may vanish in the cycle. -/
def transverse {m : ℕ} (x : State m) : ℝ := ∑ j, rate x (.inl (invader j)) * weights j

/-- Off the set x₂=x₃=0, the logarithmic growth rates of x₂/x₁² and x₃/x₁. -/
theorem first_group_rates {m : ℕ} (x : State m) :
    rate x (.inl 1) - 2*rate x (.inl 0) =
      1 - 4*(x (.inl 1) + x (.inl 2)) + 12*x (.inl 3) ∧
    rate x (.inl 2) - rate x (.inl 0) = 2 - x (.inl 1) - 3*x (.inl 2) := by
  constructor <;> norm_num [rate, coreRates] <;> ring

/-- The corrected rates for x₃⁴/(x₁²*x₂), x₄, and x₅*(∏zⱼ)*x₂³/x₁⁶.
They are strictly positive when x₃+x₄+x₅ is small in the nonnegative orthant. -/
theorem second_group_rates {m : ℕ} (x : State m) :
    4*rate x (.inl 2) - 2*rate x (.inl 0) - rate x (.inl 1) =
      7-8*x (.inl 2)-12*x (.inl 3) ∧
    rate x (.inl 3) = 1-x (.inl 3)-24*x (.inl 4) ∧
    (rate x (.inl 4) + ∑ j : Fin m, rate x (.inr j)) - 6*rate x (.inl 0) +
      3*rate x (.inl 1) = 1-12*x (.inl 2)+36*x (.inl 3)-x (.inl 4) := by
  rw [effectiveRate]
  constructor
  · norm_num [rate, coreRates]
    ring
  · exact ⟨rfl, by norm_num [rate, coreRates]; ring⟩

theorem eq_lift_of_resident_relays {m : ℕ} (x : State m) (h : ∀ j : Fin m, rate x (.inr j) = 0) :
    x = lift m (fun i => x (.inl i)) := by
  have entry_eq (j : Fin (m+1)) : entry x j = j.val + 12*x (.inl 1) := by
    refine Fin.induction ?_ (fun i ih => ?_) j
    · simp [entry]
    · have hi := h i
      change 1 + entry x i.castSucc - x (.inr i) = 0 at hi
      change x (.inr i) = (i.succ.val : ℝ) + 12*x (.inl 1)
      simp only [Fin.val_succ, Nat.cast_succ]
      rw [ih] at hi
      simp only [Fin.val_castSucc] at hi
      linarith
  funext j
  cases j with
  | inl j => rfl
  | inr j => simpa [lift,entry,Fin.val_succ] using entry_eq j.succ

private theorem core_support (c : Core) (hn : ∀ i, 0 ≤ c i) (ha : 0 < c 0)
    (hR : 0 < c 1 + c 2) (hS : 0 < c 2 + c 3 + c 4)
    (zero : c 1 = 0 ∨ c 2 = 0 ∨ c 3 = 0 ∨ c 4 = 0)
    (he : ∀ i, c i * coreRates c (12*c 1-2) i = 0) :
    ∃ k, c = nodeCore k := by
  have h₀ := (mul_eq_zero.mp (he 0)).resolve_left ha.ne'
  have h₁ := mul_eq_zero.mp (he 1)
  have h₂ := mul_eq_zero.mp (he 2)
  have h₃ := mul_eq_zero.mp (he 3)
  have h₄ := mul_eq_zero.mp (he 4)
  change 1 - c 0 + c 1 + 2*c 2 = 0 at h₀
  change c 1 = 0 ∨ 3-2*c 0-2*c 1+12*c 3 = 0 at h₁
  change c 2 = 0 ∨ 3-c 0-c 2 = 0 at h₂
  change c 3 = 0 ∨ 1-c 3-24*c 4 = 0 at h₃
  change c 4 = 0 ∨ 12*c 1-2-c 4 = 0 at h₄
  have hn₀ := hn 0
  have hn₁ := hn 1
  have hn₂ := hn 2
  have hn₃ := hn 3
  have hn₄ := hn 4
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ <;> rcases h₄ with h₄ | h₄
  all_goals first
    | exfalso; linarith
    | exfalso; rcases zero with hz | hz | hz | hz <;> linarith
    | refine ⟨0, ?_⟩; funext i; fin_cases i <;> norm_num [nodeCore] <;> linarith
    | refine ⟨1, ?_⟩; funext i; fin_cases i <;> norm_num [nodeCore] <;> linarith
    | refine ⟨2, ?_⟩; funext i; fin_cases i <;> norm_num [nodeCore] <;> linarith
    | refine ⟨3, ?_⟩; funext i; fin_cases i <;> norm_num [nodeCore] <;> linarith

/-- Only the four named nodes solve the resident equations on this part of the
boundary. These hypotheses can also apply to a mean population vector. -/
theorem protected_boundary_equilibrium {m : ℕ} (x : State m)
    (hn : ∀ i, 0 ≤ x i) (hone : 0 < x (.inl 0)) (hz : ∀ j, 0 < x (.inr j))
    (hR : 0 < x (.inl 1)+x (.inl 2)) (hS : 0 < x (.inl 2)+x (.inl 3)+x (.inl 4))
    (bd : ∃ i, x i = 0) (he : ∀ i, field x i = 0) : ∃ k, x = node m k := by
  let c : Core := fun j => x (.inl j)
  have hl : x = lift m c := eq_lift_of_resident_relays x (fun j =>
    (mul_eq_zero.mp (he (.inr j))).resolve_left (hz j).ne')
  have zero : c 1 = 0 ∨ c 2 = 0 ∨ c 3 = 0 ∨ c 4 = 0 := by
    obtain ⟨i, hi⟩ := bd
    cases i with
    | inr j => exact ((hz j).ne' hi).elim
    | inl j =>
      fin_cases j
      · exact (hone.ne' hi).elim
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr hi))
  obtain ⟨k,hk⟩ := core_support c (fun j => hn (.inl j)) hone hR hS zero (by
    intro i
    have h := he (.inl i)
    change c i * rate x (.inl i) = 0 at h
    conv at h => lhs; rhs; rw [hl, rate_lift_core]
    exact h)
  exact ⟨k, hl.trans (congrArg (lift m) hk)⟩

theorem protected_transverse_margin {m : ℕ} (x : State m)
    (hn : ∀ i, 0 ≤ x i) (hone : 0 < x (.inl 0)) (hz : ∀ j, 0 < x (.inr j))
    (hR : 0 < x (.inl 1)+x (.inl 2)) (hS : 0 < x (.inl 2)+x (.inl 3)+x (.inl 4))
    (bd : ∃ i, x i = 0) (he : ∀ i, field x i = 0) : transverse x ≤ -1/3 := by
  obtain ⟨k,rfl⟩ := protected_boundary_equilibrium x hn hone hz hR hS bd he
  change (∑ j, characteristic m k j * weights j) ≤ _
  rw [attraction_margins]
  fin_cases k <;> norm_num

end RelayChain.BoundarySupports

#print axioms RelayChain.BoundarySupports.protected_boundary_equilibrium
#print axioms RelayChain.BoundarySupports.protected_transverse_margin
