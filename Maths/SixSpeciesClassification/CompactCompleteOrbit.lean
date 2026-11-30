import Mathlib.Tactic

/-! Complete real-time trajectories inside a fully invariant set of an
injective forward semiflow. Ambient backward solution maps are not assumed. -/
namespace Maths.SixSpeciesClassification.CompactCompleteOrbit
open Set Filter Function Topology
noncomputable section
variable {X : Type*} [TopologicalSpace X]

theorem exists_complete_path (F : ℝ → X → X)
    (hpath : ∀ x, Continuous (fun t => F t x)) (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ s ≥ 0, ∀ t ≥ 0, ∀ x, F s (F t x) = F (t+s) x)
    (injective : ∀ t ≥ 0, Function.Injective (F t))
    (K : Set X) (invariant : ∀ t ≥ 0, F t '' K = K) (x : X) (hx : x ∈ K) :
    ∃ p : ℝ → X, Continuous p ∧ p 0 = x ∧ (∀ t, p t ∈ K) ∧
      ∀ t s, 0 ≤ s → F s (p t) = p (t+s) := by
  classical
  have preimages (a : ℝ) (ha : 0 ≤ a) : ∃ y ∈ K, F a y = x := by
    have h : x ∈ F a '' K := by rwa [invariant a ha]
    exact h
  choose pre hpreK hpreEq using preimages
  let p : ℝ → X := fun t => if ht : 0 ≤ t then F t x else pre (-t) (by linarith)
  have catchup (t a : ℝ) (ha : 0 ≤ a) (hta : 0 ≤ t+a) :
      F a (p t) = F (t+a) x := by
    by_cases ht : 0 ≤ t
    · simp only [p,dite_eq_left ht]
      exact hadd a ha t ht x
    · simp only [p,dite_eq_right ht]
      have hnt : 0 ≤ -t := by linarith
      calc
        F a (pre (-t) hnt) = F (t+a) (F (-t) (pre (-t) hnt)) := by
          rw [hadd _ hta _ hnt]
          congr 1
          ring
        _ = F (t+a) x := by rw [hpreEq]
  have relation (t s : ℝ) (hs : 0 ≤ s) : F s (p t) = p (t+s) := by
    let a := max 0 (-(t+s))
    have ha : 0 ≤ a := le_max_left _ _
    have hta : 0 ≤ t+s+a := by dsimp [a]; linarith [le_max_right (0:ℝ) (-(t+s))]
    apply injective a ha
    rw [hadd a ha s hs,catchup t (s+a) (add_nonneg hs ha) (by linarith),
      catchup (t+s) a ha hta]
    congr 1
    ring
  have continuous : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro t
    let a := t-1
    have hcont : Continuous (fun s : ℝ => F (s-a) (p a)) :=
      (hpath (p a)).comp (continuous_id.sub continuous_const)
    apply hcont.continuousAt.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (show a < t by dsimp [a]; linarith)] with s hs
    have h := relation a (s-a) (sub_nonneg.mpr hs.le)
    simpa only [add_sub_cancel] using h.symm
  refine ⟨p,continuous,by simp [p,h0],?_,relation⟩
  intro t
  dsimp [p]
  split_ifs with ht
  · rw [← invariant t ht]
    exact ⟨x,hx,rfl⟩
  · exact hpreK _ _

end
end Maths.SixSpeciesClassification.CompactCompleteOrbit
