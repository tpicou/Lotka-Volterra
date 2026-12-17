import Maths.SixSpeciesClassification.CondensedReturnMixture
import Maths.SixSpeciesClassification.CondensedGroupBalance
import Maths.SixSpeciesClassification.CondensedGroupRing

/-! A common support of the possible saturated mixtures supplies a second
mixture with the required zero rows. Its weights go directly into the ring
inequality, including when some candidate supports have zero mass. -/

namespace Maths.SixSpeciesClassification.CondensedReturns
open Maths.Counterexample ProfileAFormalFaces
open ProfileAUVWMixtures (Mask resident)
open FamilyFaceGeometry (cell)

/-- Apply the finite grouping conditions to a realized record. The first
mixture is used only to select a point whose support is H. All weighted
sums thereafter refer to the same second mixture. -/
theorem grouped_local_mixture_excludes {R : Type*} [Fintype R]
    (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r q : State) (d : Record)
    (hq : ∀ i, 0 < q i) (eq : ∀ i, perCapita B r q i = 0)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (agree : d.agrees (positive σ B r)) (v : LocalMixture σ B r d)
    (zero : ∀ s, 0 < v.w s → ∃ w : LocalMixture σ B r d,
      ∀ i, resident s i = true → mixtureRate σ B r w.w i = 0)
    (row : R ↪ Fin 6) (step : Equiv.Perm R) (moves : ∀ t, t ≠ step t)
    (bounds : RingEstimate row step
      (fun i j => (Matrix.of (-B))⁻¹ (σ i) (σ j)))
    (group : Mask → R) (H : Mask)
    (fixed : ∀ w : LocalMixture σ B r d, 0 < w.w H)
    (empty : ∀ t s, group s = t → d.contains s → resident s (row t) = false)
    (nonneg : ∀ t s, group s = t → d.contains s →
      resident s (row (step t)) = true ∨ d.high.testBit (64*(row (step t)).val+s.val) = true)
    (hit : ∀ t, ∃ s, group s = t ∧ (∀ w : LocalMixture σ B r d, 0 < w.w s) ∧
      resident s (row (step t)) = false ∧ d.high.testBit (64*(row (step t)).val+s.val) = true)
    (rest : ∀ t k, k ≠ row t → k ≠ row (step t) →
      (∀ s, group s = t → d.contains s → resident s k = true) ∨
      (resident H k = true ∧ ∀ s, group s ≠ t → d.contains s → resident s k = true)) :
    False := by
  obtain ⟨w,aux⟩ := zero H (fixed v)
  let face (s : Mask) := cell ((encode σ).symm s)
  let x (s : Mask) (i : Fin 6) := formalFace B r (face s) (σ i)
  let f (s : Mask) (i : Fin 6) := formalRate B r (face s) (σ i)
  have absent (s i) (h : resident s i = false) : x s i = 0 :=
    formalFace_absent _ _ _ _ (fun a =>
      Bool.false_ne_true (h.symm.trans ((mem_display σ s i).mp a)))
  have strict (s i) (h : resident s i = false)
      (bit : d.high.testBit (64*i.val+s.val) = true) : 0 < f s i :=
    (agree s i h).1 bit
  refine grouped_ring_excludes row step moves _ bounds (q ∘ σ) (fun _ => hq _)
    w.w w.nonneg x f (fun s _ => equilibrium_balance σ B r q (formalFace B r (face s))
      principal eq) group ?_ ?_ ?_ ?_ ?_ w.saturated
  · exact fun t s h hs => absent _ _ (empty t s h (w.inside _ hs))
  · intro t s _ hs
    cases h : resident s (row (step t)) with
    | false => exact (absent _ _ h).ge
    | true => exact (w.physical s hs _ ((mem_display σ s _).mpr h)).le
  · intro t s h hs
    cases hx : resident s (row (step t)) with
    | true => exact (w.resident_zero s hs _ hx).ge
    | false =>
      have bit := (nonneg t s h (w.inside _ hs)).resolve_left
        (fun a => Bool.false_ne_true (hx.symm.trans a))
      exact (strict _ _ hx bit).le
  · intro t
    obtain ⟨s,h,mass,hx,bit⟩ := hit t
    exact ⟨s,h,mass w,strict _ _ hx bit⟩
  · intro t k hi hj
    rcases rest t k hi hj with inside | ⟨atH,outside⟩
    · exact Or.inl fun s h hs => w.resident_zero s hs _ (inside s h (w.inside _ hs))
    · exact Or.inr ⟨aux k atH,fun s h hs => w.resident_zero s hs _ (outside s h (w.inside _ hs))⟩

end Maths.SixSpeciesClassification.CondensedReturns
