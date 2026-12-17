import Maths.SixSpeciesClassification.Hybrid.CAAllAlone

namespace Maths.SixSpeciesClassification.Hybrid.CAAll
open CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Parameters} {w : ℕ → ℝ} {x : ℕ → Pop}

local notation "U" => avg w x upper
local notation "T" => avg w x last
local notation "Wu" => wt w upper
local notation "Wt" => wt w last

theorem Bad.noSL (h : Bad p w x) (a : w 51 = 0) : w 43 = 0 := by
  rcases (h.nn 43 (by decide +kernel)).eq_or_lt with q|q
  · exact q.symm
  · exact False.elim ((h.sl q).ne a.symm)

theorem Bad.wupper (h : Bad p w x) : 0 < Wu := by
  rcases (h.wn up_sub).eq_or_lt with q|q
  · have a : w 51 = 0 := by
      rcases (h.nn 51 (by decide +kernel)).eq_or_lt with t|t
      · exact t.symm
      · exact False.elim ((h.lu t).ne q)
    have b := h.noSL a
    have z : 0 < Wt := by
      have e : 0 < w 43 + w 51 + Wu + Wt := by
        have m := h.mass
        simp only [wt,dot,masks,last,upper,mul_one] at m ⊢
        linarith only [m]
      rw [a,b,← q] at e
      linarith only [e]
    exfalso
    apply h.only_last z
    intro i
    have t := h.reduced i
    rw [h.row last_sub,a,b,← q] at t
    linarith only [t]
  · exact q

theorem Bad.wlast (h : Bad p w x) : 0 < Wt := by
  have wu := h.wupper
  rcases (h.wn last_sub).eq_or_lt with q|q
  · have a : w 51 = 0 := by
      rcases (h.nn 51 (by decide +kernel)).eq_or_lt with t|t
      · exact t.symm
      · exact False.elim ((Bad.paid wu q.le (h.ud t wu) h.meanD).1.ne q)
    exfalso
    apply h.only_upper wu
    intro i
    have t := h.reduced i
    rw [h.row up_sub,a,h.noSL a,← q] at t
    linarith only [t]
  · exact q

/-- The actual weighted population averages produce the two grouped states
in the earlier four-state contradiction. They may include every U and H type. -/
theorem Bad.cycle (h : Bad p w x) :
    Cycle p (x 43) (x 51) U T ∧ Mass p (x 43) (x 51) U T (w 43) (w 51) Wu Wt := by
  have wu := h.wupper
  have z := h.wlast
  have tc := h.tc wu z
  have mc := h.meanC
  obtain ⟨w43,sc⟩ := Bad.paid z (h.nn 43 (by decide +kernel)) tc
    (show Wt * rate p T C + w 43 * rate p (x 43) C ≤ 0 by rw [add_comm]; exact mc)
  have w51 := h.sl w43
  have ud := h.ud w51 wu
  have td := (Bad.paid wu z.le ud h.meanD).2
  have uA := (h.live_avg up_sub wu A (by decide +kernel))
  have uC := (h.live_avg up_sub wu C (by decide +kernel))
  have uE := (h.live_avg up_sub wu E (by decide +kernel))
  have tB := (h.live_avg last_sub z B (by decide +kernel))
  have d := h.avg_nonneg up_sub wu D (fun m hm q => h.nonneg (up_sub m hm) q D)
  refine ⟨⟨(h.live 43 (by decide +kernel) w43 B rfl).1,(h.off 43 (by decide +kernel) w43 C rfl),
    (h.off 43 (by decide +kernel) w43 E rfl),(h.live 43 (by decide +kernel) w43 A rfl).2,
    (h.live 43 (by decide +kernel) w43 B rfl).2,sc.le,(h.live 43 (by decide +kernel) w43 D rfl).2,h.se w43,
    (h.off 51 (by decide +kernel) w51 B rfl),(h.live 51 (by decide +kernel) w51 C rfl).1,
    (h.off 51 (by decide +kernel) w51 E rfl),(h.live 51 (by decide +kernel) w51 A rfl).2,h.lb w51,
    (h.live 51 (by decide +kernel) w51 C rfl).2,(h.live 51 (by decide +kernel) w51 D rfl).2,h.le w51,
    (h.live 51 (by decide +kernel) w51 F rfl).2,h.uB wu,uC.1,d,uE.1,uA.2,h.ub wu,uC.2,ud,
    uE.2,h.uf wu,tB.1,h.ta z,tB.2,tc,td.le,(h.tc_bound wu z).le,h.cap wu z td⟩,
    ⟨w43,w51,wu,z,?_,?_,?_,?_⟩⟩
  · linarith only [h.meanE]
  · linarith only [h.meanB]
  · linarith only [h.meanD]
  · linarith only [mc]

/-- Every nonempty mixture on the nine faces passing the single and pair
gain tests has a strictly positive weighted growth coordinate. -/
theorem positive_mean (h : Faces p w x) :
    ∃ i, 0 < dot w (fun m => rate p (x m) i) masks := by
  by_contra hn
  have bad : Bad p w x := ⟨h,fun i => le_of_not_gt (fun t => hn ⟨i,t⟩)⟩
  exact CA.cycle_excludes bad.cycle.1 bad.cycle.2

open Lean Elab Command in
run_cmd do
  for decl in #[``Bad.noSL, ``Bad.wupper, ``Bad.wlast, ``Bad.cycle, ``positive_mean] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
