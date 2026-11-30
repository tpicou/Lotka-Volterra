import Maths.SixSpeciesClassification.DistinctPooledCycle
import Maths.SixSpeciesClassification.ProfileAUVWMixtures

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters
open ProfileAUVWMixtures (Mask)

noncomputable section

/-- The positive combination of rows zero and five removes population zero. -/
def combined (z : Parameters) (x : State) := growth z x 0 + growth z x 5 / z.k

theorem combined_identity (z : Parameters) (x : State) (hk : 0 < z.k) :
    z.k * combined z x = z.C5n + (z.k*z.a+z.p)*x 1 +
      (z.k*z.t+z.l)*x 3 + z.k*z.n*x 4 - z.P*x 5 := by
  simp [combined,growth,C5n,P,T,a0]
  field_simp [hk.ne']
  ring

private theorem term_eq {D G N w : ℝ} (hD : 0 < D) (hw : 0 ≤ w)
    (id : 0 < w → D*G = N) : w*G = N*(w/D) := by
  rcases hw.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [← id h]
    field_simp [hD.ne']

/-- After discarding nonnegative growth vectors, these are the possible support cells. -/
def coreFaces : List Mask := [26,27,28,37,44,50,51]

theorem pooled_faces_exclusion (z : Parameters) (hz : Positives z) (x : Mask → State) (w : Mask → ℝ)
    (hw : ∀ s, 0 ≤ w s) (ha : 0 < w 26 + w 27) (hb : 0 < w 28) (hc : 0 < w 37)
    (source : 0 < w 50 + w 51)
    (face : ∀ s, 0 < w s → FacePhysical z s.val (x s))
    (res : ∀ s : Mask, ∀ i : Fin 6, Present s.val i → growth z (x s) i = 0)
    (A : FacePhysical z 26 (x 26)) (pair : ∀ j : Fin 6, j ≠ 0 → x 27 j = x 26 j)
    (gainA : 0 < growth z (x 26) 5)
    (gainF : 0 < w 50 → 0 < growth z (x 50) 2)
    (gainE : 0 < w 51 → 0 < growth z (x 51) 2)
    (sat : ∀ i, (coreFaces.map (fun s => w s * growth z (x s) i)).sum ≤ 0) : False := by
  have B := face 28 hb
  have C := face 37 hc
  have Q := Q_pos hz
  have P := P_pos hz
  have R := R_pos hz
  have V := VD_pos hz
  have PQ := mul_pos P Q
  have C5 : 0 < z.C5n := by rw [← coordinate37_5 C]; exact mul_pos P (C.positive 5 (by decide))
  have nonnegative (s : Mask) (h : 0 < w s) (j : Fin 6) : 0 ≤ x s j := by
    by_cases inFace : Present s.val j
    · exact ((face s h).positive j inFace).le
    · rw [(face s h).absent j inFace]
  have combinedB : 0 < combined z (x 28) := by
    apply (mul_pos_iff_of_pos_left hz.k).mp
    rw [combined_identity z _ hz.k,B.absent 5 (by decide),mul_zero,sub_zero]
    have h1 := nonnegative 28 hb 1; have h3 := nonnegative 28 hb 3
    have h4 := nonnegative 28 hb 4
    have := hz.k; have := hz.a; have := hz.p; have := hz.t; have := hz.l; have := hz.n
    positivity
  have sameCombined : combined z (x 27) = combined z (x 26) := by
    apply mul_left_cancel₀ hz.k.ne'
    simp only [combined_identity z _ hz.k,pair 1 (by decide),pair 3 (by decide),
      pair 4 (by decide),pair 5 (by decide)]
  have sameTwo : growth z (x 27) 2 = growth z (x 26) 2 := by
    simp [growth,pair 1 (by decide),pair 2 (by decide),pair 4 (by decide),pair 5 (by decide)]
  have five (s : Mask) (branch : s = 26 ∨ s = 27) (h : 0 < w s) : 0 < growth z (x s) 5 := by
    rcases branch with rfl | rfl
    · exact gainA
    have inc := mul_pos hz.k ((face 27 h).positive 0 (by decide))
    simp [growth,A.absent 0 (by decide),pair 1 (by decide),pair 3 (by decide),pair 5 (by decide)] at gainA ⊢
    nlinarith only [gainA,inc]
  have fiveWeighted : 0 < w 26 * growth z (x 26) 5 + w 27 * growth z (x 27) 5 := by
    rcases (hw 26).eq_or_lt with a | a
    · rw [← a,zero_add] at ha
      rw [← a,zero_mul,zero_add]
      exact mul_pos ha (five 27 (Or.inr rfl) ha)
    rcases (hw 27).eq_or_lt with b | b
    · rw [← b,zero_mul,add_zero]
      exact mul_pos a gainA
    exact add_pos (mul_pos a gainA) (mul_pos b (five 27 (Or.inr rfl) b))
  have B5 : 0 < z.B5n := by
    have h := sat 5
    simp only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      res 37 5 (by decide),res 44 5 (by decide),res 50 5 (by decide),res 51 5 (by decide),mul_zero] at h
    have negative : growth z (x 28) 5 < 0 := by
      by_contra! nonneg
      linarith only [h,fiveWeighted,mul_nonneg hb.le nonneg]
    have product := mul_neg_of_pos_of_neg R negative
    rw [growth28_5 B] at product
    exact neg_lt_zero.mp product
  have t37_3 : w 37 * growth z (x 37) 3 = (z.C3n)*(w 37/(z.P)) :=
    term_eq P (hw 37) (fun h => growth37_3 (face 37 h))
  have t37_4 : w 37 * growth z (x 37) 4 = (-z.C4n)*(w 37/(z.P)) :=
    term_eq P (hw 37) (fun h => growth37_4 (face 37 h))
  have t44_0 : w 44 * growth z (x 44) 0 = (-z.D0n)*(w 44/(z.VD)) :=
    term_eq V (hw 44) (fun h => growth44_0 (face 44 h))
  have t44_4 : w 44 * growth z (x 44) 4 = (z.D4n)*(w 44/(z.VD)) :=
    term_eq V (hw 44) (fun h => growth44_4 (face 44 h))
  have t50_0 : w 50 * growth z (x 50) 0 = (z.F0n)*(w 50/(z.Q)) :=
    term_eq Q (hw 50) (fun h => growth50_0 (face 50 h))
  have t50_2 : w 50 * growth z (x 50) 2 = (z.F2n)*(w 50/(z.Q)) :=
    term_eq Q (hw 50) (fun h => growth50_2 (face 50 h))
  have t50_3 : w 50 * growth z (x 50) 3 = (-z.F3n)*(w 50/(z.Q)) :=
    term_eq Q (hw 50) (fun h => growth50_3 (face 50 h))
  have t51_2 : w 51 * growth z (x 51) 2 = (z.E2n)*(w 51/(z.P*z.Q)) :=
    term_eq PQ (hw 51) (fun h => growth51_2 (face 51 h))
  have t51_3 : w 51 * growth z (x 51) 3 = (-z.E3n)*(w 51/(z.P*z.Q)) :=
    term_eq PQ (hw 51) (fun h => growth51_3 (face 51 h))

  have a0 := term_eq Q ha.le (fun _ => growth26_0 A)
  have a2 := term_eq Q ha.le (fun _ => growth26_2 A)
  change (w 26+w 27)*growth z (x 26) 0 = _ at a0
  change (w 26+w 27)*growth z (x 26) 2 = _ at a2
  have C2 : 0 < z.C2n := by rw [← coordinate37_2 C]; exact mul_pos P (C.positive 2 (by decide))
  have D4 : 0 < z.D4n := by
    dsimp [D4n,Li,Lj]
    have := d0_pos hz; have : 0 < z.K := add_pos_of_pos_of_nonneg hz.k hz.p
    have := hz.i; have := hz.h; have := hz.f; have := hz.e; have := hz.g; have := hz.l; have := hz.j
    positivity
  have scaledSource : 0 < w 50/z.Q + w 51/(z.P*z.Q) := by
    rcases (hw 50).eq_or_lt with h | h
    · rw [← h,zero_add] at source
      rw [← h,zero_div,zero_add]; exact div_pos source PQ
    · exact add_pos_of_pos_of_nonneg (div_pos h Q) (div_nonneg (hw 51) PQ.le)
  apply pooled_cycle_exclusion hz ((w 26+w 27)/z.Q) (w 37/z.P) (w 44/z.VD)
    (w 50/z.Q) (w 51/(z.P*z.Q)) (div_pos ha Q) (div_pos hc P)
    (div_nonneg (hw 44) V.le) (div_nonneg (hw 50) Q.le) (div_nonneg (hw 51) PQ.le) scaledSource
  · intro h
    have wpos := (div_pos_iff_of_pos_right Q).mp h
    rw [← growth50_2 (face 50 wpos)]; exact mul_pos Q (gainF wpos)
  · intro h
    have wpos := (div_pos_iff_of_pos_right PQ).mp h
    rw [← growth51_2 (face 51 wpos)]; exact mul_pos PQ (gainE wpos)
  · intro _ h
    have wpos := (div_pos_iff_of_pos_right PQ).mp h
    rw [← insertion_zero_n,← coordinate51_0 (face 51 wpos)]
    exact mul_pos PQ ((face 51 wpos).positive 0 (by decide))
  · exact C2
  · intro h
    have wpos := (div_pos_iff_of_pos_right V).mp h
    rw [← coordinate44_2 (face 44 wpos)]; exact mul_pos V ((face 44 wpos).positive 2 (by decide))
  · exact B5
  · exact D4
  · have total : (coreFaces.map (fun s => w s * combined z (x s))).sum ≤ 0 := by
      have h := add_nonpos (sat 0) (div_nonpos_of_nonpos_of_nonneg (sat 5) hz.k.le)
      simp only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        combined,mul_add,← mul_div_assoc,add_div] at h ⊢
      linarith only [h]
    have resident5 (s : Mask) (h : Present s.val 5) : combined z (x s) = growth z (x s) 0 := by
      simp [combined,res s 5 h]
    simp only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      resident5 37 (by decide),resident5 44 (by decide),resident5 50 (by decide),
      resident5 51 (by decide),res 37 0 (by decide),res 51 0 (by decide),mul_zero,zero_add,
      sameCombined,t44_0,t50_0] at total
    have better : growth z (x 26) 0 ≤ combined z (x 26) := by
      dsimp [combined]; linarith only [(div_pos gainA hz.k).le]
    nlinarith only [total,mul_le_mul_of_nonneg_left better ha.le,mul_pos hb combinedB,a0]
  · have h := sat 2
    simp only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,zero_add,mul_zero,
      res 28 2 (by decide),res 37 2 (by decide),res 44 2 (by decide),t50_2,
      t51_2,sameTwo] at h
    nlinarith only [h,a2]
  · have h := sat 3
    simp only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,zero_add,mul_zero,
      res 26 3 (by decide),res 27 3 (by decide),res 28 3 (by decide),res 44 3 (by decide),
      t37_3,t50_3,t51_3] at h
    linarith only [h]
  · have h := sat 4
    simp only [coreFaces,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,zero_add,mul_zero,
      res 26 4 (by decide),res 27 4 (by decide),res 28 4 (by decide),res 50 4 (by decide),
      res 51 4 (by decide),t37_4,t44_4] at h
    linarith only [h]
end

end Maths.SixSpeciesClassification.BulkDistinct
