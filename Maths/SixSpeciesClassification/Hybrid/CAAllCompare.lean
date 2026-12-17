import Maths.SixSpeciesClassification.Hybrid.CAAllUpper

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

/-- The E and F balances force positive D growth on the entire U group. -/
theorem Bad.ud (h : Bad p w x) (w51 : 0 < w 51) (wu : 0 < Wu) :
    0 < rate p U D := by
  have lB := (h.off 51 (by decide +kernel) w51 B rfl)
  have lE := (h.off 51 (by decide +kernel) w51 E rfl)
  have uB := h.uB wu
  have lb := h.lb w51
  have ub := h.ub wu
  have le' := h.le w51
  have uf := h.uf wu
  have lf := (h.live 51 (by decide +kernel) w51 F rfl).2
  have ld := (h.live 51 (by decide +kernel) w51 D rfl)
  have la := (h.live 51 (by decide +kernel) w51 A rfl).2
  have ua := (h.live_avg up_sub wu A (by decide +kernel)).2
  have ue := (h.live_avg up_sub wu E (by decide +kernel))
  have ue' := ue.2
  simp only [rate,lB,lE,uB] at lb ub le' uf lf ld la ua ue'
  have f : U F < x 51 F := by
    apply lt_of_mul_lt_mul_left _ p.hd
    linarith only [lb,ub]
  have d : U D ≤ x 51 D := by
    by_contra hn
    have gd := h.ud_weak wu (ld.1.trans (lt_of_not_ge hn))
    simp only [rate] at gd
    have c : x 51 C < U C := by
      by_contra hle
      linarith only [lf,uf,f,mul_le_mul_of_nonneg_left (le_of_not_gt hle) p.hm,
        mul_le_mul_of_nonneg_left (lt_of_not_ge hn).le p.hn]
    have a : U A ≤ x 51 A := by
      linarith only [la,ua,mul_le_mul_of_nonneg_left c.le p.ha,mul_nonneg p.hb ue.1.le]
    linarith only [gd,ld.2,lt_of_not_ge hn,mul_le_mul_of_nonneg_left c.le p.hh,
      mul_le_mul_of_nonneg_left a p.hp]
  have a : x 51 A < U A := by
    apply lt_of_mul_lt_mul_left _ p.hj
    linarith only [le',ue',ue.1,mul_le_mul_of_nonneg_left d p.hk,
      mul_le_mul_of_nonneg_left f.le p.ht]
  have c : U C < x 51 C := by
    apply lt_of_mul_lt_mul_left _ p.ha
    linarith only [la,ua,a,mul_nonneg p.hb ue.1.le]
  have d' : U D < x 51 D := by
    apply lt_of_mul_lt_mul_left _ p.hn
    linarith only [lf,uf,f,mul_le_mul_of_nonneg_left c.le p.hm]
  simp only [rate]
  linarith only [ld.2,d',mul_le_mul_of_nonneg_left a.le p.hp,
    mul_le_mul_of_nonneg_left c.le p.hh]

theorem Bad.tf (h : Bad p w x) (wu : 0 < Wu) {y : Pop} (b : 0 < y B)
    (rb : rate p y B = 0) : U F < y F := by
  have ub := h.ub wu
  simp only [rate,h.uB wu] at rb ub
  apply lt_of_mul_lt_mul_left _ p.hd
  linarith only [rb,ub,b]

theorem Bad.c_bound (h : Bad p w x) (wu : 0 < Wu) :
    ∀ m ∈ last, 0 < w m → x m C < U C := by
  intro m hm q
  have c := (h.live_avg up_sub wu C (by decide +kernel)).1
  simp only [last,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · rw [(h.off 44 (by decide +kernel) q C rfl)]; exact c
  · rw [(h.off 45 (by decide +kernel) q C rfl)]; exact c
  · rw [(h.off 46 (by decide +kernel) q C rfl)]; exact c
  · have b := (h.live 60 (by decide +kernel) q B rfl)
    have f := h.tf wu b.1 b.2
    have jf := (h.live 60 (by decide +kernel) q F rfl).2
    have uf := h.uf wu
    have d := h.avg_nonneg up_sub wu D (fun m a t => h.nonneg (up_sub m a) t D)
    simp only [rate,h.uB wu,(h.off 60 (by decide +kernel) q D rfl)] at jf uf
    apply lt_of_mul_lt_mul_left _ p.hm
    linarith only [jf,uf,f,mul_nonneg p.hl b.1.le,mul_nonneg p.hn d]

theorem Bad.tc_bound (h : Bad p w x) (wu : 0 < Wu) (z : 0 < Wt) : T C < U C :=
  h.avg_lt last_sub z C (h.c_bound wu)

/-- A deficit of E population at the last mean would force a D gain
on the last group without any compensating loss on U. -/
theorem Bad.tc (h : Bad p w x) (wu : 0 < Wu) (z : 0 < Wt) :
    0 < rate p T C := by
  have b := (h.live_avg last_sub z B (by decide +kernel))
  have f := h.tf wu b.1 b.2
  have c := h.tc_bound wu z
  have e : U E ≤ T E := by
    by_contra hn
    have a : U A ≤ T A := by
      have ua := (h.live_avg up_sub wu A (by decide +kernel)).2
      have ta := h.ta z
      simp only [rate] at ua ta
      linarith only [ua,ta,mul_le_mul_of_nonneg_left c.le p.ha,
        mul_le_mul_of_nonneg_left (lt_of_not_ge hn).le p.hb]
    have d : T D < U D := by
      have ue := (h.live_avg up_sub wu E (by decide +kernel)).2
      have te := (h.live_avg last_sub z E (by decide +kernel)).2
      simp only [rate,h.uB wu] at ue te
      apply lt_of_mul_lt_mul_left _ p.hk
      linarith only [ue,te,lt_of_not_ge hn,mul_nonneg p.ho b.1.le,
        mul_le_mul_of_nonneg_left a p.hj,mul_le_mul_of_nonneg_left f.le p.ht]
    have t := h.avg_nonneg last_sub z D (fun m hm q => h.nonneg (last_sub m hm) q D)
    have gu := h.ud_weak wu (t.trans_lt d)
    have gt : 0 < rate p T D := by
      simp only [rate] at gu ⊢
      linarith only [gu,d,mul_le_mul_of_nonneg_left a p.hp,mul_le_mul_of_nonneg_left c.le p.hh]
    exact h.meanD.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg wu.le gu) (mul_pos z gt))
  have uc := (h.live_avg up_sub wu C (by decide +kernel)).2
  simp only [rate,h.uB wu] at uc ⊢
  linarith only [uc,c,mul_nonneg p.he b.1.le,mul_le_mul_of_nonneg_left f.le p.hg,
    mul_le_mul_of_nonneg_left e p.hf]

theorem Bad.cap (h : Bad p w x) (wu : 0 < Wu) (z : 0 < Wt)
    (td : rate p T D < 0) : T D + p.h * T C ≤ p.h * U C := by
  have r : p.r D ≤ p.h * U C := by
    by_contra hn
    have a : 0 ≤ Wt * rate p T D := by
      rw [h.row last_sub]
      apply h.dot_nn last_sub
      intro m hm q
      have e := last_sub m hm
      cases v : bit m D with
      | true => exact (h.live m e q D v).2.ge
      | false =>
        simp only [rate,h.off m e q D v]
        linarith only [lt_of_not_ge hn,mul_nonneg p.hp (h.nonneg e q A),
          mul_le_mul_of_nonneg_left (h.c_bound wu m hm q).le p.hh]
    exact (mul_neg_of_pos_of_neg z td).not_ge a
  have point (m : ℕ) (hm : m ∈ last) (q : 0 < w m) :
      0 ≤ p.h*U C - (x m D + p.h*x m C) := by
    cases v : bit m D with
    | false =>
      rw [h.off m (last_sub m hm) q D v,zero_add]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.c_bound wu m hm q).le p.hh)
    | true =>
      have zero : ∀ i ∈ last, bit i D = true → bit i A = false := by decide +kernel
      have d := (h.live m (last_sub m hm) q D v).2
      simp only [rate,h.off m (last_sub m hm) q A (zero m hm v)] at d
      linarith only [r,d]
  have b := h.dot_nn last_sub (f := fun m => p.h*U C - (x m D + p.h*x m C)) point
  rw [dot_sub,dot_const,dot_add,dot_mul,← h.pop last_sub,← h.pop last_sub] at b
  apply le_of_mul_le_mul_left _ z
  linarith only [b]

open Lean Elab Command in
run_cmd do
  for decl in #[``Bad.ud, ``Bad.tf, ``Bad.c_bound, ``Bad.tc_bound, ``Bad.tc, ``Bad.cap] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
