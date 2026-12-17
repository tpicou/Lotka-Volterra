import Maths.SixSpeciesClassification.Hybrid.CAAllLaw

namespace Maths.SixSpeciesClassification.Hybrid.CAAll
open CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

variable {p : Parameters} {w : ℕ → ℝ} {x : ℕ → Pop}

variable {ss : List ℕ}

/-- An empty group has no active member. -/
theorem Faces.dead (h : Faces p w x) (b : Block ss) (z : wt w ss = 0) :
    ∀ m ∈ ss, w m = 0 := by
  induction ss with
  | nil => simp
  | cons n ns ih =>
    rw [wt_cons] at z
    have c : Block ns := fun i hi => b i (.tail _ hi)
    have v := h.wn c
    have u := h.nn n (b n (.head _))
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · linarith only [u,v,z]
    · exact ih c (by linarith only [u,v,z]) m hm

theorem Faces.wp (h : Faces p w x) (b : Block ss) {m : ℕ} (hm : m ∈ ss)
    (a : 0 < w m) : 0 < wt w ss := by
  rcases (h.wn b).eq_or_lt with z|t
  · exact False.elim (a.ne (h.dead b z.symm m hm).symm)
  · exact t

theorem Faces.nz (h : Faces p w x) (b : Block ss) (a : 0 < wt w ss) :
    ∃ m ∈ ss, 0 < w m := by
  induction ss with
  | nil => exact False.elim ((lt_irrefl (0 : ℝ)) a)
  | cons n ns ih =>
    rw [wt_cons] at a
    rcases (h.nn n (b n (.head _))).eq_or_lt with z|t
    · obtain ⟨m,hm,q⟩ := ih (fun i hi => b i (.tail _ hi)) (by linarith only [a,z])
      exact ⟨m,.tail _ hm,q⟩
    · exact ⟨n,.head _,t⟩

theorem Faces.dot_nn (h : Faces p w x) (b : Block ss) {f : ℕ → ℝ}
    (a : ∀ m ∈ ss, 0 < w m → 0 ≤ f m) : 0 ≤ dot w f ss := by
  induction ss with
  | nil => exact le_rfl
  | cons m ms ih =>
    rw [dot]
    refine add_nonneg ?_ (ih (fun i hi => b i (.tail _ hi)) (fun i hi => a i (.tail _ hi)))
    rcases (h.nn m (b m (.head _))).eq_or_lt with z|q
    · rw [← z,zero_mul]
    · exact mul_nonneg q.le (a m (.head _) q)

theorem Faces.hit (h : Faces p w x) (b : Block ss) {f : ℕ → ℝ}
    (a : ∀ m ∈ ss, 0 < w m → 0 ≤ f m) {i : ℕ} (e : i ∈ ss)
    (wi : 0 < w i) (fi : 0 < f i) : 0 < dot w f ss := by
  induction ss with
  | nil => cases e
  | cons m ms ih =>
    have c : Block ms := fun j hj => b j (.tail _ hj)
    have d : ∀ j ∈ ms, 0 < w j → 0 ≤ f j := fun j hj => a j (.tail _ hj)
    rw [dot]
    rcases List.mem_cons.mp e with rfl|e
    · exact add_pos_of_pos_of_nonneg (mul_pos wi fi) (h.dot_nn c d)
    · refine add_pos_of_nonneg_of_pos ?_ (ih c d e)
      rcases (h.nn m (b m (.head _))).eq_or_lt with z|q
      · rw [← z,zero_mul]
      · exact mul_nonneg q.le (a m (.head _) q)

theorem Faces.dot_zero (h : Faces p w x) (b : Block ss) {f : ℕ → ℝ}
    (a : ∀ m ∈ ss, 0 < w m → f m = 0) : dot w f ss = 0 := by
  induction ss with
  | nil => rfl
  | cons m ms ih =>
    rw [dot,ih (fun i hi => b i (.tail _ hi)) (fun i hi => a i (.tail _ hi)),add_zero]
    rcases (h.nn m (b m (.head _))).eq_or_lt with z|q
    · rw [← z,zero_mul]
    · rw [a m (.head _) q,mul_zero]

theorem Faces.dot_pos (h : Faces p w x) (b : Block ss) (v : 0 < wt w ss) {f : ℕ → ℝ}
    (a : ∀ m ∈ ss, 0 < w m → 0 < f m) : 0 < dot w f ss := by
  obtain ⟨i,e,t⟩ := h.nz b v
  exact h.hit b (fun j hj q => (a j hj q).le) e t (a i e t)

theorem Faces.avg_pos (h : Faces p w x) (b : Block ss) (v : 0 < wt w ss)
    (i : Species) (a : ∀ m ∈ ss, 0 < w m → 0 < x m i) : 0 < avg w x ss i := by
  apply pos_of_mul_pos_right _ v.le
  rw [h.pop b]
  exact h.dot_pos b v a

theorem Faces.avg_nonneg (h : Faces p w x) (b : Block ss) (v : 0 < wt w ss)
    (i : Species) (a : ∀ m ∈ ss, 0 < w m → 0 ≤ x m i) : 0 ≤ avg w x ss i := by
  apply nonneg_of_mul_nonneg_right _ v
  rw [h.pop b]
  exact h.dot_nn b a

theorem Faces.avg_lt (h : Faces p w x) (b : Block ss) (v : 0 < wt w ss)
    (i : Species) {c : ℝ} (a : ∀ m ∈ ss, 0 < w m → x m i < c) : avg w x ss i < c := by
  have e := h.dot_pos b v (f := fun m => c - x m i)
    (fun j hj q => sub_pos.mpr (a j hj q))
  rw [dot_sub,dot_const,← h.pop b] at e
  exact lt_of_mul_lt_mul_left (sub_pos.mp e) v.le

theorem Faces.live_avg (h : Faces p w x) (b : Block ss) (v : 0 < wt w ss)
    (i : Species) (a : ∀ m ∈ ss, bit m i = true) :
    0 < avg w x ss i ∧ rate p (avg w x ss) i = 0 := by
  refine ⟨h.avg_pos b v i (fun m hm q => (h.live m (b m hm) q i (a m hm)).1),?_⟩
  apply mul_left_cancel₀ v.ne'
  rw [h.row b,mul_zero]
  exact h.dot_zero b (fun m hm q => (h.live m (b m hm) q i (a m hm)).2)

theorem Faces.nonneg (h : Faces p w x) {m : ℕ} (hm : m ∈ masks) (t : 0 < w m)
    (i : Species) : 0 ≤ x m i := by
  cases z : bit m i with
  | false => exact (h.off m hm t i z).ge
  | true => exact (h.live m hm t i z).1.le

theorem Faces.clear (h : Faces p w x) {m : ℕ} (hm : m ∈ masks) {i : Species}
    (e : bit m i = true) : w m * rate p (x m) i = 0 := by
  rcases (h.nn m hm).eq_or_lt with z|q
  · rw [← z,zero_mul]
  · rw [(h.live m hm q i e).2,mul_zero]

theorem Faces.clear_all (h : Faces p w x) (b : Block ss) (i : Species)
    (e : ∀ m ∈ ss, bit m i = true) :
    wt w ss * rate p (avg w x ss) i = 0 := by
  rw [h.row b]
  exact h.dot_zero b (fun m hm q => (h.live m (b m hm) q i (e m hm)).2)

theorem Faces.solo (h : Faces p w x) {m : ℕ} (hm : m ∈ masks)
    (q : 0 < w m) (e : ∀ n ∈ masks, n ≠ m → w n = 0)
    (bad : ∀ i, dot w (fun n => rate p (x n) i) masks ≤ 0) : False := by
  obtain ⟨i,t⟩ := h.gain m hm q
  have a (n : ℕ) (hn : n ∈ masks) (qn : 0 < w n) : 0 ≤ rate p (x n) i := by
    by_cases u : n = m
    · exact u.symm ▸ t.le
    · exact False.elim (qn.ne (e n hn u).symm)
  exact (bad i).not_gt (h.hit (ss := masks) (fun _ he => he) (f := fun n => rate p (x n) i) a hm q t)

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.dead, ``Faces.wp, ``Faces.nz, ``Faces.dot_nn, ``Faces.hit, ``Faces.dot_zero, ``Faces.dot_pos, ``Faces.avg_pos, ``Faces.avg_nonneg, ``Faces.avg_lt, ``Faces.live_avg, ``Faces.nonneg, ``Faces.clear, ``Faces.clear_all, ``Faces.solo] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
