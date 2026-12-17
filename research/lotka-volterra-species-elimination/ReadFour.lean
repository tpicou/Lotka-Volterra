import Maths.LotkaVolterraRelayReduction

/-! Hands-on entry point for the claims and table in Paper IV. -/
open Maths.LotkaVolterraRelayReduction Catalogue Catalogue.SupportTable NonnegativeLift

theorem table_and_cycles (i : Fin 7) :
    let d := catalogueModel i
    d.Verified ∧ OriginalWeightsWork d (catalogueSlots i) ∧
    (AllLifts d.source d.reduced (catalogueSlots i) ↔ i = 2 ∨ i = 3 ∨ i = 6) ∧
    Summary i (table i) (pivots i) (feasible i) (negative i) (minima i) ∧
    ∀ a T, (a,T) ∈ tests → ∀ h : ℝ,
      ((∃ x, OnSupport (d.reduced.face a).data T x ∧
        height (d.source.face a).data (catalogueSlots i a) x = h) ↔
        ∃ q : ℚ, result i (table i) (a,T) = some q ∧ (q : ℝ) = h) :=
  ⟨all_seven i, (seven_original_weights i).1, catalogue_lift_verdict i, (all_rows i).2,
   fun a T tested => exact_entry i _ (all_rows i).1 a T tested⟩

#print axioms inherit_weights
#print axioms target_persists
#print axioms ProfileDomination.weighted_margin
#print axioms ProfileDomination.separator
#print axioms preserves_cycle
#print axioms seven_end_to_end
#print axioms test_count
#print axioms totals
#print axioms table_and_cycles
#print axioms N1_transfer
#print axioms printed_origin
