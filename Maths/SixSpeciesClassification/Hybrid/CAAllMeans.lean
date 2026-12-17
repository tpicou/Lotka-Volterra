import Maths.SixSpeciesClassification.Hybrid.CAAllAverage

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

theorem Bad.reduced (h : Bad p w x) (i : Species) :
    w 43 * rate p (x 43) i + w 51 * rate p (x 51) i +
      Wu * rate p U i + Wt * rate p T i ≤ 0 := by
  rw [h.row up_sub,h.row last_sub]
  have a := h.mean i
  simp only [masks,upper,last,dot] at a ⊢
  linarith only [a]

theorem Bad.meanA (h : Bad p w x) : Wt * rate p T A ≤ 0 := by
  have a := h.reduced A
  rw [h.clear (m := 43) (i := A) (by decide +kernel) rfl,
    h.clear (m := 51) (i := A) (by decide +kernel) rfl,
    h.clear_all up_sub A (by decide +kernel)] at a
  linarith only [a]

theorem Bad.meanB (h : Bad p w x) : w 51 * rate p (x 51) B + Wu * rate p U B ≤ 0 := by
  have a := h.reduced B
  rw [h.clear (m := 43) (i := B) (by decide +kernel) rfl,
    h.clear_all last_sub B (by decide +kernel)] at a
  linarith only [a]

theorem Bad.meanC (h : Bad p w x) : w 43 * rate p (x 43) C + Wt * rate p T C ≤ 0 := by
  have a := h.reduced C
  rw [h.clear (m := 51) (i := C) (by decide +kernel) rfl,
    h.clear_all up_sub C (by decide +kernel)] at a
  linarith only [a]

theorem Bad.meanD (h : Bad p w x) : Wu * rate p U D + Wt * rate p T D ≤ 0 := by
  have a := h.reduced D
  rw [h.clear (m := 43) (i := D) (by decide +kernel) rfl,
    h.clear (m := 51) (i := D) (by decide +kernel) rfl] at a
  linarith only [a]

theorem Bad.meanE (h : Bad p w x) : w 43 * rate p (x 43) E + w 51 * rate p (x 51) E ≤ 0 := by
  have a := h.reduced E
  rw [h.clear_all up_sub E (by decide +kernel),
    h.clear_all last_sub E (by decide +kernel)] at a
  linarith only [a]

theorem Bad.meanF (h : Bad p w x) : Wu * rate p U F ≤ 0 := by
  have a := h.reduced F
  rw [h.clear (m := 43) (i := F) (by decide +kernel) rfl,
    h.clear (m := 51) (i := F) (by decide +kernel) rfl,
    h.clear_all last_sub F (by decide +kernel)] at a
  linarith only [a]

theorem Faces.gain43 (h : Faces p w x) (w43 : 0 < w 43) :
    0 < rate p (x 43) C ∨ 0 < rate p (x 43) E := by
  obtain ⟨i,r⟩ := h.gain 43 (by decide +kernel) w43
  cases i
  · exact False.elim (r.ne (h.live 43 (by decide +kernel) w43 A rfl).2.symm)
  · exact False.elim (r.ne (h.live 43 (by decide +kernel) w43 B rfl).2.symm)
  · exact Or.inl r
  · exact False.elim (r.ne (h.live 43 (by decide +kernel) w43 D rfl).2.symm)
  · exact Or.inr r
  · exact False.elim (r.ne (h.live 43 (by decide +kernel) w43 F rfl).2.symm)

theorem Faces.gain51 (h : Faces p w x) (w51 : 0 < w 51) :
    0 < rate p (x 51) B ∨ 0 < rate p (x 51) E := by
  obtain ⟨i,r⟩ := h.gain 51 (by decide +kernel) w51
  cases i
  · exact False.elim (r.ne (h.live 51 (by decide +kernel) w51 A rfl).2.symm)
  · exact Or.inl r
  · exact False.elim (r.ne (h.live 51 (by decide +kernel) w51 C rfl).2.symm)
  · exact False.elim (r.ne (h.live 51 (by decide +kernel) w51 D rfl).2.symm)
  · exact Or.inr r
  · exact False.elim (r.ne (h.live 51 (by decide +kernel) w51 F rfl).2.symm)

theorem Faces.p22_23 (h : Faces p w x) (a : 0 < w 22) (b : 0 < w 23) :
    0 < rate p (x 22) D := by
  rcases h.pair 22 (by decide +kernel) 23 (by decide +kernel) (by decide +kernel) a b with
    ⟨i,d,e,r⟩ | ⟨i,d,e,r⟩
  · cases i
    · cases d
    · cases e
    · cases d
    · exact r
    · cases d
    · cases e
  · cases i
    · cases d
    · cases e
    · cases d
    · cases d
    · cases d
    · cases e

theorem Faces.p22_54 (h : Faces p w x) (a : 0 < w 22) (b : 0 < w 54) :
    0 < rate p (x 22) F := by
  rcases h.pair 22 (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) a b with
    ⟨i,d,e,r⟩ | ⟨i,d,e,r⟩
  · cases i
    · cases d
    · cases e
    · cases d
    · cases e
    · cases d
    · exact r
  · cases i
    · cases d
    · cases e
    · cases d
    · cases e
    · cases d
    · cases d

theorem Faces.p23_54 (h : Faces p w x) (a : 0 < w 23) (b : 0 < w 54) :
    0 < rate p (x 23) F ∨ 0 < rate p (x 54) D := by
  rcases h.pair 23 (by decide +kernel) 54 (by decide +kernel) (by decide +kernel) a b with
    ⟨i,d,e,r⟩ | ⟨i,d,e,r⟩
  · cases i
    · cases d
    · cases e
    · cases d
    · cases d
    · cases d
    · exact Or.inl r
  · cases i
    · cases d
    · cases e
    · cases d
    · exact Or.inr r
    · cases d
    · cases d

theorem Faces.p44_46 (h : Faces p w x) (a : 0 < w 44) (b : 0 < w 46) :
    0 < rate p (x 44) A := by
  rcases h.pair 44 (by decide +kernel) 46 (by decide +kernel) (by decide +kernel) a b with
    ⟨i,d,e,r⟩ | ⟨i,d,e,r⟩
  · cases i
    · exact r
    · cases d
    · cases e
    · cases e
    · cases d
    · cases d
  · cases i
    · cases d
    · cases d
    · cases e
    · cases e
    · cases d
    · cases d

theorem Bad.uf (h : Bad p w x) (wu : 0 < Wu) : rate p U F ≤ 0 :=
  nonpos_of_mul_nonpos_right h.meanF wu

theorem Bad.ta (h : Bad p w x) (wt' : 0 < Wt) : rate p T A ≤ 0 :=
  nonpos_of_mul_nonpos_right h.meanA wt'

theorem Faces.uB (h : Faces p w x) (wu : 0 < Wu) : U B = 0 := by
  apply mul_left_cancel₀ wu.ne'
  rw [h.pop up_sub,mul_zero]
  have a : ∀ m ∈ upper, bit m B = false := by decide +kernel
  exact h.dot_zero up_sub (fun m hm q => h.off m (up_sub m hm) q B (a m hm))

theorem Bad.paid {a b v y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (t : 0 < v) (e : a*v + b*y ≤ 0) : 0 < b ∧ y < 0 := by
  have k : b*y < 0 := by linarith only [e,mul_pos ha t]
  rcases hb.eq_or_lt with z|q
  · rw [← z,zero_mul] at k
    exact False.elim (lt_irrefl _ k)
  · exact ⟨q,neg_of_mul_neg_right k hb⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``Bad.reduced, ``Bad.meanA, ``Bad.meanB, ``Bad.meanC, ``Bad.meanD, ``Bad.meanE, ``Bad.meanF, ``Faces.gain43, ``Faces.gain51, ``Faces.p22_23, ``Faces.p22_54, ``Faces.p23_54, ``Faces.p44_46, ``Bad.uf, ``Bad.ta, ``Faces.uB, ``Bad.paid] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
