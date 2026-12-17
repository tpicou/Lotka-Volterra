import Maths.SixSpeciesClassification.Hybrid.CAAllMeans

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

/-- Face 43 dominates each member of the last group on A, D, F and B. -/
theorem Bad.se (h : Bad p w x) (w43 : 0 < w 43) : 0 < rate p (x 43) E := by
  rcases (h.wn last_sub).eq_or_lt with z|z
  · rcases h.gain43 w43 with c|e
    · have k := h.meanC
      rw [← z,zero_mul] at k
      linarith only [k,mul_pos w43 c]
    · exact e
  obtain ⟨m,hm,q⟩ := h.nz last_sub z
  have mm := last_sub m hm
  have sa := (h.live 43 (by decide +kernel) w43 A rfl)
  have sd := (h.live 43 (by decide +kernel) w43 D rfl)
  have sf := (h.live 43 (by decide +kernel) w43 F rfl).2
  have sb := (h.live 43 (by decide +kernel) w43 B rfl).2
  have yt := h.live m mm q
  have g (i : Species) (a : ∀ n ∈ last, bit n i = true) := yt i (a m hm)
  have fb := (g B (by decide +kernel)).2
  have ff := (g F (by decide +kernel)).2
  have fe := g E (by decide +kernel)
  have act : x m A ≤ x 43 A := by
    cases a : bit m A with
    | false => rw [h.off m mm q A a]; exact sa.1.le
    | true =>
      have ma := (yt A a).2
      have s := sa.2
      simp only [rate,(h.off 43 (by decide +kernel) w43 C rfl),(h.off 43 (by decide +kernel) w43 E rfl)] at s ma
      linarith only [s,ma,mul_nonneg p.ha (h.nonneg mm q C),mul_nonneg p.hb fe.1.le]
  have d : x m D ≤ x 43 D := by
    cases a : bit m D with
    | false => rw [h.off m mm q D a]; exact sd.1.le
    | true =>
      have md := (yt D a).2
      have s := sd.2
      simp only [rate,(h.off 43 (by decide +kernel) w43 C rfl)] at s md
      linarith only [s,md,mul_nonneg p.hh (h.nonneg mm q C),mul_le_mul_of_nonneg_left act p.hp]
  simp only [rate,(h.off 43 (by decide +kernel) w43 C rfl)] at fb sb ff sf
  have f : x m F ≤ x 43 F := by
    by_contra hn
    have u := lt_of_not_ge hn
    have b : x 43 B ≤ x m B := by
      linarith only [fb,sb,mul_le_mul_of_nonneg_left u.le p.hd]
    linarith only [ff,sf,u,mul_nonneg p.hm (h.nonneg mm q C),
      mul_le_mul_of_nonneg_left d p.hn,mul_le_mul_of_nonneg_left b p.hl]
  have b : x m B ≤ x 43 B := by
    linarith only [fb,sb,mul_le_mul_of_nonneg_left f p.hd]
  have me := fe.2
  simp only [rate,(h.off 43 (by decide +kernel) w43 E rfl)] at me ⊢
  linarith only [me,fe.1,mul_le_mul_of_nonneg_left act p.hj,mul_le_mul_of_nonneg_left d p.hk,
    mul_le_mul_of_nonneg_left b p.ho,mul_le_mul_of_nonneg_left f p.ht]

theorem Bad.sl (h : Bad p w x) (w43 : 0 < w 43) : 0 < w 51 :=
  (Bad.paid w43 (h.nn 51 (by decide +kernel)) (h.se w43) h.meanE).1

theorem Bad.le (h : Bad p w x) (w51 : 0 < w 51) : rate p (x 51) E ≤ 0 := by
  have e := h.meanE
  rcases (h.nn 43 (by decide +kernel)).eq_or_lt with z|q
  · rw [← z,zero_mul,zero_add] at e
    exact nonpos_of_mul_nonpos_right e w51
  · exact (Bad.paid q w51.le (h.se q) e).2.le

theorem Bad.lb (h : Bad p w x) (w51 : 0 < w 51) : 0 < rate p (x 51) B :=
  (h.gain51 w51).resolve_right (not_lt.mpr (h.le w51))

theorem Bad.lu (h : Bad p w x) (w51 : 0 < w 51) : 0 < Wu :=
  (Bad.paid w51 (h.wn up_sub) (h.lb w51) h.meanB).1

theorem Bad.ub (h : Bad p w x) (wu : 0 < Wu) : rate p U B ≤ 0 := by
  have e := h.meanB
  rcases (h.nn 51 (by decide +kernel)).eq_or_lt with z|q
  · rw [← z,zero_mul,zero_add] at e
    exact nonpos_of_mul_nonpos_right e wu
  · exact (Bad.paid q wu.le (h.lb q) e).2.le

theorem Bad.vf (h : Bad p w x) (w54 : 0 < w 54) : w 23 * rate p (x 23) F ≤ 0 := by
  have a : 0 ≤ w 22 * rate p (x 22) F := by
    rcases (h.nn 22 (by decide +kernel)).eq_or_lt with z|q
    · rw [← z,zero_mul]
    · exact mul_nonneg q.le (h.p22_54 q w54).le
  have f := h.meanF
  rw [h.row up_sub] at f
  simp only [upper,dot,add_zero,h.clear (m := 54) (i := F) (by decide +kernel) rfl] at f
  linarith only [f,a]

theorem Bad.d54 (h : Bad p w x) (w23 : 0 < w 23) (w54 : 0 < w 54) :
    0 < rate p (x 54) D := by
  exact (h.p23_54 w23 w54).resolve_left
    (not_lt.mpr (nonpos_of_mul_nonpos_right (h.vf w54) w23))

theorem Bad.u_dn (h : Bad p w x) (w23 : 0 < w 23) :
    ∀ i ∈ upper, 0 < w i → 0 ≤ rate p (x i) D := by
  intro i hi q
  simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact (h.p22_23 q w23).le
  · exact (h.live 23 (by decide +kernel) w23 D rfl).2.ge
  · exact (h.d54 w23 q).le

theorem Bad.ud_weak (h : Bad p w x) (wu : 0 < Wu) (a : 0 < U D) : 0 ≤ rate p U D := by
  have w23 : 0 < w 23 := by
    rcases (h.nn 23 (by decide +kernel)).eq_or_lt with z|q
    · have e : Wu * U D = 0 := by
        rw [h.pop up_sub]
        apply h.dot_zero up_sub
        intro i hi qi
        simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl
        · exact (h.off 22 (by decide +kernel) qi D rfl)
        · exact False.elim (qi.ne z)
        · exact (h.off 54 (by decide +kernel) qi D rfl)
      exact False.elim ((mul_pos wu a).ne e.symm)
    · exact q
  apply nonneg_of_mul_nonneg_right _ wu
  rw [h.row up_sub]
  exact h.dot_nn up_sub (h.u_dn w23)

open Lean Elab Command in
run_cmd do
  for decl in #[``Bad.se, ``Bad.sl, ``Bad.le, ``Bad.lb, ``Bad.lu, ``Bad.ub, ``Bad.vf, ``Bad.d54, ``Bad.u_dn, ``Bad.ud_weak] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
