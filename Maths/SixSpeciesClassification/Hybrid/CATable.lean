import Maths.SixSpeciesClassification.Hybrid.CARows

/-! Selection of the occupied rows in the C to A problem. The disjunctions
cover the six choices of U and H. No signs or populations are required of
a row of zero weight. We allow both optional slots on every branch. -/
namespace Maths.SixSpeciesClassification.Hybrid.CA
open Joint60Support (Species)
open Joint60Support.Species
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- One occupied row, with exactly one strictly positive invasion rate. -/
structure Entry (p : Parameters) (x : Pop) (members : List Species) (gain : Species) : Prop where
  live (i : Species) : i ∈ members → 0 < x i
  missing (i : Species) : i ∉ members → x i = 0
  eqn (i : Species) : i ∈ members → rate p x i = 0
  positive : 0 < rate p x gain
  loss (i : Species) : i ∉ members → i ≠ gain → rate p x i ≤ 0

/-- The nine permitted row types occupy at most six slots. Weights need
only positive total mass, with no normalization required. -/
structure Table (p : Parameters) (s l u v h j : Pop)
    (ws wl wu wv wh wj : ℝ) : Prop where
  ns : 0 ≤ ws
  nl : 0 ≤ wl
  nu : 0 ≤ wu
  nv : 0 ≤ wv
  nh : 0 ≤ wh
  nj : 0 ≤ wj
  mass : 0 < ws + wl + wu + wv + wh + wj
  srow : 0 < ws → Entry p s [A,B,D,F] E
  lrow : 0 < wl → Entry p l [A,C,D,F] B
  urow : 0 < wu → Entry p u [A,C,E] D ∨ Entry p u [A,C,E,F] D
  vrow : 0 < wv → Entry p v [A,C,D,E] F
  hrow : 0 < wh → Entry p h [A,B,E,F] C ∨ Entry p h [B,E,F] C ∨ Entry p h [B,D,E,F] C
  jrow : 0 < wj → Entry p j [B,C,E,F] A

/-- Vanishing resident contributions, including unoccupied slots. -/
theorem weighted_zero {w x : ℝ} (n : 0 ≤ w) (z : 0 < w → x = 0) : w * x = 0 := by
  rcases n.eq_or_lt with h | h
  · rw [← h,zero_mul]
  · rw [z h,mul_zero]

theorem Table.occupation {p : Parameters} {s l u v h j : Pop} {ws wl wu wv wh wj : ℝ}
    (t : Table p s l u v h j ws wl wu wv wh wj)
    (mean : ∀ i : Species, ws * rate p s i + wl * rate p l i +
      wu * rate p u i + wv * rate p v i + wh * rate p h i + wj * rate p j i ≤ 0) :
    Occupation p s l u v h j ws wl wu wv wh wj := by
  have zs (i : Species) (hi : i ∈ [A,B,D,F]) : ws * rate p s i = 0 :=
    weighted_zero t.ns fun hs => (t.srow hs).eqn i hi
  have zl (i : Species) (hi : i ∈ [A,C,D,F]) : wl * rate p l i = 0 :=
    weighted_zero t.nl fun hl => (t.lrow hl).eqn i hi
  have zu (i : Species) (hi : i ∈ [A,C,E]) : wu * rate p u i = 0 := by
    apply weighted_zero t.nu
    intro hu
    rcases t.urow hu with z | z
    · exact z.eqn i hi
    · exact z.eqn i (List.mem_append_left [F] hi)
  have zv (i : Species) (hi : i ∈ [A,C,D,E]) : wv * rate p v i = 0 :=
    weighted_zero t.nv fun hv => (t.vrow hv).eqn i hi
  have zh (i : Species) (hi : i ∈ [B,E,F]) : wh * rate p h i = 0 := by
    apply weighted_zero t.nh
    intro hh
    rcases t.hrow hh with z | z | z
    · exact z.eqn i (List.mem_cons_of_mem _ hi)
    · exact z.eqn i hi
    · apply z.eqn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
      exact hi.imp_right Or.inr
  have zj (i : Species) (hi : i ∈ [B,C,E,F]) : wj * rate p j i = 0 :=
    weighted_zero t.nj fun hj => (t.jrow hj).eqn i hi
  have dpos (hu : 0 < wu) : 0 < wu * rate p u D := by
    apply mul_pos hu
    rcases t.urow hu with z | z <;> exact z.positive
  -- V needs a loss at U. J needs a loss at H.
  have vu (hv : 0 < wv) : 0 < wu := by
    by_contra! hn
    have z := congrArg (fun x => x * rate p u F) (le_antisymm hn t.nu)
    simp only [zero_mul] at z
    linarith only [mean F,zs F (by decide),zl F (by decide),zh F (by decide),
      zj F (by decide),z,mul_pos hv (t.vrow hv).positive]
  have jh (hj : 0 < wj) : 0 < wh := by
    by_contra! hn
    have z := congrArg (fun x => x * rate p h A) (le_antisymm hn t.nh)
    simp only [zero_mul] at z
    linarith only [mean A,zs A (by decide),zl A (by decide),zu A (by decide),
      zv A (by decide),z,mul_pos hj (t.jrow hj).positive]
  -- H needs S, S needs L, L needs U or V, and U needs H or J.
  have hs (hh : 0 < wh) : 0 < ws := by
    have cpos : 0 < rate p h C := by
      rcases t.hrow hh with z | z | z <;> exact z.positive
    by_contra! hn
    have z := congrArg (fun x => x * rate p s C) (le_antisymm hn t.ns)
    simp only [zero_mul] at z
    linarith only [mean C,zl C (by decide),zu C (by decide),zv C (by decide),
      zj C (by decide),z,mul_pos hh cpos]
  have sl (ps : 0 < ws) : 0 < wl := by
    by_contra! hn
    have z := congrArg (fun x => x * rate p l E) (le_antisymm hn t.nl)
    simp only [zero_mul] at z
    linarith only [mean E,zu E (by decide),zv E (by decide),zh E (by decide),
      zj E (by decide),z,mul_pos ps (t.srow ps).positive]
  have lu (pl : 0 < wl) : 0 < wu := by
    by_contra! hn
    have hv : wv ≤ 0 := le_of_not_gt fun e => (vu e).not_ge hn
    have m := mean B
    rw [le_antisymm hn t.nu,le_antisymm hv t.nv,zero_mul,zero_mul] at m
    linarith only [m,zs B (by decide),zh B (by decide),zj B (by decide),
      mul_pos pl (t.lrow pl).positive]
  have uh (pu : 0 < wu) : 0 < wh := by
    by_contra! hn
    have hj : wj ≤ 0 := le_of_not_gt fun e => (jh e).not_ge hn
    have m := mean D
    rw [le_antisymm hn t.nh,le_antisymm hj t.nj,zero_mul,zero_mul] at m
    linarith only [m,zs D (by decide),zl D (by decide),zv D (by decide),dpos pu]
  have ps : 0 < ws := by
    by_contra! ns
    have nh : wh ≤ 0 := le_of_not_gt fun e => (hs e).not_ge ns
    have nj : wj ≤ 0 := le_of_not_gt fun e => (jh e).not_ge nh
    have nu : wu ≤ 0 := le_of_not_gt fun e => (uh e).not_ge nh
    have nv : wv ≤ 0 := le_of_not_gt fun e => (vu e).not_ge nu
    have nl : wl ≤ 0 := le_of_not_gt fun e => (lu e).not_ge nu
    linarith only [t.mass,ns,nl,nu,nv,nh,nj]
  have pl := sl ps
  have pu := lu pl
  have ph := uh pu
  have sr := t.srow ps
  have lr := t.lrow pl
  have ur : u B = 0 ∧ 0 < u C ∧ 0 ≤ u D ∧ 0 < u E ∧ rate p u A = 0 ∧
      rate p u B ≤ 0 ∧ rate p u C = 0 ∧ 0 < rate p u D ∧ rate p u E = 0 := by
    rcases t.urow pu with z | z <;>
      exact ⟨z.missing B (by decide),z.live C (by decide),(z.missing D (by decide)).ge,
        z.live E (by decide),z.eqn A (by decide),z.loss B (by decide) (by decide),
        z.eqn C (by decide),z.positive,z.eqn E (by decide)⟩
  have hr : 0 < h B ∧ h C = 0 ∧ rate p h B = 0 ∧ 0 < rate p h C ∧
      rate p h E = 0 ∧ rate p h F = 0 := by
    rcases t.hrow ph with z | z | z <;>
      exact ⟨z.live B (by decide),z.missing C (by decide),z.eqn B (by decide),
        z.positive,z.eqn E (by decide),z.eqn F (by decide)⟩
  have hd : (h D = 0 ∨ (h A = 0 ∧ rate p h D = 0 ∧ 0 < wj)) ∧ rate p h D ≤ 0 := by
    rcases t.hrow ph with z | z | z
    · exact ⟨.inl (z.missing D (by decide)),z.loss D (by decide) (by decide)⟩
    · exact ⟨.inl (z.missing D (by decide)),z.loss D (by decide) (by decide)⟩
    · have hj : 0 < wj := by
        by_contra! hn
        have m := mean D
        rw [le_antisymm hn t.nj,zero_mul,z.eqn D (by decide),mul_zero] at m
        linarith only [m,zs D (by decide),zl D (by decide),zv D (by decide),dpos pu]
      exact ⟨.inr ⟨z.missing A (by decide),z.eqn D (by decide),hj⟩,(z.eqn D (by decide)).le⟩
  obtain ⟨ub,uc,ud,ue,ua0,ub0,uc0,ud0,ue0⟩ := ur
  obtain ⟨hb,hc,hb0,hc0,he0,hf0⟩ := hr
  refine ⟨ps,pl,pu,t.nv,ph,t.nj,sr.live B (by decide),sr.missing C (by decide),
    sr.missing E (by decide),sr.eqn A (by decide),sr.eqn B (by decide),
    sr.loss C (by decide) (by decide),sr.eqn D (by decide),sr.positive,sr.eqn F (by decide),
    lr.missing B (by decide),lr.live C (by decide),lr.missing E (by decide),
    lr.eqn A (by decide),lr.positive,lr.eqn C (by decide),lr.eqn D (by decide),
    lr.loss E (by decide) (by decide),lr.eqn F (by decide),
    ub,uc,ud,ue,ua0,ub0,uc0,ud0,ue0,?_,hb,hc,hd.1,hb0,hc0,hd.2,he0,hf0,?_,mean⟩
  · intro hv
    have z := t.vrow hv
    exact ⟨z.missing B (by decide),z.live C (by decide),(z.live D (by decide)).le,
      z.live E (by decide),z.eqn A (by decide),z.loss B (by decide) (by decide),
      z.eqn C (by decide),z.eqn D (by decide),z.eqn E (by decide)⟩
  · intro hj
    have z := t.jrow hj
    exact ⟨z.missing A (by decide),z.live B (by decide),z.missing D (by decide),
      z.eqn B (by decide),z.eqn C (by decide),z.loss D (by decide) (by decide),
      z.eqn E (by decide),z.eqn F (by decide)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``weighted_zero, ``Table.occupation] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.CA
