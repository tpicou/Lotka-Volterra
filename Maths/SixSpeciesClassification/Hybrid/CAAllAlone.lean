import Maths.SixSpeciesClassification.Hybrid.CAAllCompare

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

/-- On a group carrying all the means, a strict gain at one active
member requires a distinct active member with a strict loss. -/
theorem Faces.offset (h : Faces p w x) {ss : List ℕ} (b : Block ss)
    (bad : ∀ i, dot w (fun n => rate p (x n) i) ss ≤ 0)
    {m : ℕ} (hm : m ∈ ss) (q : 0 < w m)
    {i : Species} (g : 0 < rate p (x m) i) :
    ∃ n ∈ ss, 0 < w n ∧ n ≠ m ∧ rate p (x n) i < 0 := by
  by_contra hn
  have a (n : ℕ) (e : n ∈ ss) (r : 0 < w n) : 0 ≤ rate p (x n) i := by
    by_cases z : n = m
    · rw [z]; exact g.le
    · exact le_of_not_gt (fun t => hn ⟨n,e,r,z,t⟩)
  exact (bad i).not_gt (h.hit b (f := fun j => rate p (x j) i) a hm q g)

theorem Faces.another (h : Faces p w x) {ss : List ℕ} (b : Block ss)
    (bad : ∀ i, dot w (fun n => rate p (x n) i) ss ≤ 0)
    {m : ℕ} (hm : m ∈ ss) (q : 0 < w m) : ∃ n ∈ ss, 0 < w n ∧ n ≠ m := by
  obtain ⟨i,g⟩ := h.gain m (b m hm) q
  obtain ⟨n,e,r,z,_⟩ := h.offset b bad hm q g
  exact ⟨n,e,r,z⟩

theorem Bad.only_upper (h : Bad p w x) (wu : 0 < Wu)
    (bad : ∀ i, dot w (fun n => rate p (x n) i) upper ≤ 0) : False := by
  rcases (h.nn 23 (by decide +kernel)).eq_or_lt with z|q
  · obtain ⟨m,hm,t⟩ := h.nz up_sub wu
    obtain ⟨n,hn,r,ne⟩ := h.another up_sub bad hm t
    have both : 0 < w 22 ∧ 0 < w 54 := by
      simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hm hn
      rcases hm with rfl|rfl|rfl <;> rcases hn with rfl|rfl|rfl
      all_goals first | exact ⟨t,r⟩ | exact ⟨r,t⟩ | exact False.elim (ne rfl) |
        exact False.elim (t.ne z) | exact False.elim (r.ne z)
    obtain ⟨j,hj,a,_,neg⟩ :=
      h.offset up_sub bad (m := 22) (by decide +kernel) both.1 (h.p22_54 both.1 both.2)
    simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact neg.not_ge (h.p22_54 both.1 both.2).le
    · exact a.ne z
    · exact neg.not_ge (h.live 54 (by decide +kernel) a F rfl).2.ge
  · obtain ⟨m,hm,t,ne⟩ := h.another up_sub bad (m := 23) (by decide +kernel) q
    have g : 0 < rate p (x m) D := by
      simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · exact h.p22_23 t q
      · exact False.elim (ne rfl)
      · exact h.d54 q t
    obtain ⟨n,hn,r,_,neg⟩ := h.offset up_sub bad hm t g
    exact neg.not_ge (h.u_dn q n hn r)

/-- With J active, every other terminal member has positive C growth. -/
theorem Faces.j_gain (h : Faces p w x) (w60 : 0 < w 60) {m : ℕ}
    (hm : m ∈ last) (q : 0 < w m) (ne : m ≠ 60) : 0 < rate p (x m) C := by
  have mm := last_sub m hm
  have c : ∀ n ∈ last, n ≠ 60 → bit n C = false := by decide +kernel
  have mc := h.off m mm q C (c m hm ne)
  have e (i : Species) (b : ∀ n ∈ last, bit n i = true) :=
    (h.live m mm q i (b m hm)).2
  have mb := e B (by decide +kernel)
  have mf := e F (by decide +kernel)
  have me := e E (by decide +kernel)
  have jb := (h.live 60 (by decide +kernel) w60 B rfl).2
  have jc := (h.live 60 (by decide +kernel) w60 C rfl)
  have je := (h.live 60 (by decide +kernel) w60 E rfl).2
  have jf := (h.live 60 (by decide +kernel) w60 F rfl).2
  simp only [rate,mc,(h.off 60 (by decide +kernel) w60 D rfl)] at mb mf jb jf
  have f : x 60 F ≤ x m F := by
    by_contra hn
    have u := lt_of_not_ge hn
    have b : x m B ≤ x 60 B := by
      linarith only [jb,mb,mul_le_mul_of_nonneg_left u.le p.hd]
    linarith only [jf,mf,u,mul_nonneg p.hm jc.1.le,mul_nonneg p.hn (h.nonneg mm q D),
      mul_le_mul_of_nonneg_left b p.hl]
  have b : x 60 B ≤ x m B := by
    linarith only [jb,mb,mul_le_mul_of_nonneg_left f p.hd]
  have a : x 60 E ≤ x m E := by
    simp only [rate,(h.off 60 (by decide +kernel) w60 A rfl),(h.off 60 (by decide +kernel) w60 D rfl)] at je me
    linarith only [je,me,mul_nonneg p.hj (h.nonneg mm q A),mul_nonneg p.hk (h.nonneg mm q D),
      mul_le_mul_of_nonneg_left b p.ho,mul_le_mul_of_nonneg_left f p.ht]
  have u := jc.2
  simp only [rate,mc] at u ⊢
  linarith only [u,jc.1,mul_le_mul_of_nonneg_left b p.he,mul_le_mul_of_nonneg_left a p.hf,
    mul_le_mul_of_nonneg_left f p.hg]

theorem Bad.only_last (h : Bad p w x) (z : 0 < Wt)
    (bad : ∀ i, dot w (fun n => rate p (x n) i) last ≤ 0) : False := by
  have w60 : w 60 = 0 := by
    rcases (h.nn 60 (by decide +kernel)).eq_or_lt with e|q
    · exact e.symm
    obtain ⟨m,hm,t,ne⟩ := h.another last_sub bad (m := 60) (by decide +kernel) q
    obtain ⟨n,hn,r,_,neg⟩ := h.offset last_sub bad hm t (h.j_gain q hm t ne)
    by_cases a : n = 60
    · rw [a] at neg; exact False.elim (neg.not_ge (h.live 60 (by decide +kernel) q C rfl).2.ge)
    · exact False.elim (neg.not_ge (h.j_gain q hn r a).le)
  have w45 : w 45 = 0 := by
    rcases (h.nn 45 (by decide +kernel)).eq_or_lt with e|q
    · exact e.symm
    have rd : 0 < p.r D := by
      have u := (h.live 45 (by decide +kernel) q D rfl)
      have e := u.2
      simp only [rate,(h.off 45 (by decide +kernel) q C rfl),(h.off 45 (by decide +kernel) q A rfl)] at e
      linarith only [e,u.1]
    have gd (n : ℕ) (hn : n ∈ last) (t : 0 < w n) (ne : n ≠ 45) :
        0 < rate p (x n) D := by
      have c : ∀ i ∈ last, i ≠ 45 → i ≠ 60 → bit i C = false ∧ bit i D = false :=
        by decide +kernel
      have a := c n hn ne (by intro a; rw [a,w60] at t; exact t.ne rfl)
      have b := last_sub n hn
      simp only [rate,h.off n b t C a.1,h.off n b t D a.2]
      linarith only [rd,mul_nonneg p.hp (h.nonneg b t A)]
    obtain ⟨m,hm,t,ne⟩ := h.another last_sub bad (m := 45) (by decide +kernel) q
    obtain ⟨n,hn,r,_,neg⟩ := h.offset last_sub bad hm t (gd m hm t ne)
    by_cases a : n = 45
    · rw [a] at neg; exact False.elim (neg.not_ge (h.live 45 (by decide +kernel) q D rfl).2.ge)
    · exact False.elim (neg.not_ge (gd n hn r a).le)
  have left (n : ℕ) (hn : n ∈ last) (a : 0 < w n) : n = 44 ∨ n = 46 := by
    simp only [last,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact False.elim (a.ne w45.symm)
    · exact Or.inr rfl
    · exact False.elim (a.ne w60.symm)
  obtain ⟨m,hm,t⟩ := h.nz last_sub z
  obtain ⟨n,hn,r,ne⟩ := h.another last_sub bad hm t
  have both : 0 < w 44 ∧ 0 < w 46 := by
    rcases left m hm t with rfl|rfl <;> rcases left n hn r with rfl|rfl
    all_goals first | exact ⟨t,r⟩ | exact ⟨r,t⟩ | exact False.elim (ne rfl)
  obtain ⟨j,hj,v,_,neg⟩ := h.offset last_sub bad (m := 44) (by decide +kernel)
    both.1 (h.p44_46 both.1 both.2)
  rcases left j hj v with rfl|rfl
  · exact neg.not_ge (h.p44_46 both.1 both.2).le
  · exact neg.not_ge (h.live 46 (by decide +kernel) v A rfl).2.ge

open Lean Elab Command in
run_cmd do
  for decl in #[``Faces.offset, ``Faces.another, ``Bad.only_upper, ``Faces.j_gain, ``Bad.only_last] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CAAll
