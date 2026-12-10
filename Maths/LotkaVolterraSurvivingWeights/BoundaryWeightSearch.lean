import Maths.LotkaVolterraSurvivingWeights.RationalBoundarySlice

/-! From rational LV coefficients to finite inequalities on unknown real weights. -/
namespace Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch
open RationalConeSearch SchurWeights
open Maths.SixSpeciesClassification.ResidentMeanBridge
variable {n : ℕ}

structure Model (n : ℕ) where
  A : Fin n → Fin n → ℚ
  r : Vec n

namespace Model
variable (M : Model n)
def row (i : Fin n) : Vec (n+1) := Fin.cons (M.r i) (M.A i)
noncomputable def growth := affineGrowth (fun i j => (M.A i j : ℝ)) (cast M.r)
noncomputable def score (w : Space n) : Space (n+1) →ₗ[ℝ] ℝ :=
  ∑ i, w i • form (M.row i)

theorem score_apply (w : Space n) (x : Space (n+1)) :
    M.score w x = ∑ i, w i * form (M.row i) x := by simp [score,LinearMap.sum_apply,smul_eq_mul]

theorem row_apply (x : Space (n+1)) (i : Fin n) :
    form (M.row i) x = (M.r i : ℝ) * x 0 + ∑ j, (M.A i j : ℝ) * x j.succ := by
  rw [form_apply, Fin.sum_univ_succ]; simp [row]

private theorem row_point (x : Space n) (i : Fin n) :
    form (M.row i) (Fin.cons 1 x) = M.growth x i := by
  simp [M.row_apply,growth,RationalConeSearch.cast,affineGrowth]

theorem profile_score (w : Space n) (g : Vec (n+1)) :
    form (fun i => dot (M.row i) g) w = M.score w (cast g) := by
  rw [form_apply,M.score_apply]
  simp_rw [form_cast,mul_comm (w _)]

def supportRows (T : Finset (Fin n)) : List (Vec (n+1)) :=
  (List.finRange n).flatMap (fun i =>
    if i ∈ T then [M.row i, -(M.row i)] else [-(axis i.succ)])

private theorem form_neg {d : ℕ} (a : Vec d) (x : Space d) :
    form (-a) x = -form a x := by
  simp [form_apply, Pi.neg_apply, neg_mul]

theorem form_axis {d : ℕ} (i : Fin d) (x : Space d) : form (axis i) x = x i := by
  rw [form_apply]
  change (∑ j, cast (axis i) j * x j) = x i
  simp [cast_axis,ite_mul]

theorem feasible_iff (T : Finset (Fin n)) (y : Space (n+1)) :
    Feasible (M.supportRows T) y ↔
      (∀ j, 0 ≤ y j) ∧ (∀ i ∈ T, form (M.row i) y = 0) ∧ (∀ i ∉ T, y i.succ = 0) := by
  have mem (i : Fin n) (a : Vec (n+1))
      (h : a ∈ (if i ∈ T then [M.row i,-M.row i] else [-(axis i.succ)] : List _)) :
      a ∈ M.supportRows T := List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩
  constructor
  · rintro ⟨hn,hr⟩
    refine ⟨hn,fun i hi => ?_,fun i hi => ?_⟩
    · have a := hr _ (mem i (M.row i) (by simp [hi]))
      have b := hr _ (mem i (-M.row i) (by simp [hi]))
      rw [form_neg] at b
      linarith
    · have b := hr _ (mem i (-(axis i.succ)) (by simp [hi]))
      rw [form_neg,form_axis] at b
      exact le_antisymm (neg_nonneg.mp b) (hn _)
  · rintro ⟨hn,hr,hz⟩
    refine ⟨hn,fun a ha => ?_⟩
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
    by_cases h : i ∈ T
    · simp [h] at hi
      rcases hi with rfl | rfl
      · exact (hr i h).ge
      · rw [form_neg,hr i h]; simp
    · simp [h] at hi
      subst a
      rw [form_neg,form_axis,hz i h]; simp

private theorem slices_iff (S : Finset (Fin n)) (w : Space n) :
    (∀ T : Finset (Fin n), ¬ S ⊆ T → Slice (M.supportRows T) (M.score w)) ↔
      Certificate M.growth S w := by
  classical
  constructor
  · intro slices x hn ⟨k,hk,hzero⟩ eq
    let T := Finset.univ.filter (fun i => 0 < x i)
    have member (i) : i ∈ T ↔ 0 < x i := by simp [T]
    have missing : ¬ S ⊆ T := fun h => ((member k).mp (h hk)).ne' hzero
    have feasible : Feasible (M.supportRows T) (Fin.cons 1 x) := by
      apply (M.feasible_iff _ _).2
      refine ⟨Fin.cases (by norm_num) (fun i => by simpa using hn i),fun i hi => ?_,fun i hi => ?_⟩
      · rw [M.row_point]; exact (mul_eq_zero.mp (eq i)).resolve_left ((member i).mp hi).ne'
      · exact le_antisymm (le_of_not_gt (fun pos => hi ((member i).mpr pos))) (hn i)
    simpa only [M.score_apply,M.row_point] using slices T missing _ feasible (by norm_num)
  · intro cert T missing y feasible ht
    obtain ⟨hn,hr,hz⟩ := (M.feasible_iff _ _).1 feasible
    let x : Space n := fun i => y i.succ / y 0
    have repr : y = y 0 • Fin.cons 1 x := by
      ext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp
      · change y i.succ = y 0 * (y i.succ / y 0)
        field_simp
    have link (i) : form (M.row i) y = y 0 * M.growth x i := by
      calc
        _ = form (M.row i) (y 0 • Fin.cons 1 x) := congrArg _ repr
        _ = _ := by rw [map_smul,M.row_point]; rfl
    obtain ⟨k,hk,absent⟩ := Finset.not_subset.mp missing
    have h := cert x (fun i => div_nonneg (hn _) ht.le) ⟨k,hk,by simp [x,hz k absent]⟩ (by
      intro i
      by_cases hi : i ∈ T
      · rw [(mul_eq_zero.mp ((link i).symm.trans (hr i hi))).resolve_left ht.ne',mul_zero]
      · simp [x,hz i hi])
    rw [M.score_apply]
    simp_rw [link,mul_left_comm (w _) (y 0)]
    rw [← Finset.mul_sum]
    exact mul_pos ht h

def faceCuts (T : Finset (Fin n)) : List (Cut n) :=
  let G := rays (n+1) (M.supportRows T)
  if live G then G.map (fun g =>
    let rates := Vector.ofFn (fun i => dot (M.row i) g)
    ⟨rates.get, decide (0 < g 0)⟩) else []

private theorem table_get (v : Vec n) : (Vector.ofFn v).get = v := by
  funext i
  simp [Vector.get]
  apply congrArg v
  apply Fin.ext
  rfl

private theorem faceCuts_iff (T : Finset (Fin n)) (w : Space n) :
    (∀ c ∈ M.faceCuts T, c.holds w) ↔ Slice (M.supportRows T) (M.score w) := by
  rw [slice_iff]
  unfold faceCuts
  dsimp only
  split
  · rename_i h
    simp only [h,true_implies,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
      Cut.holds,decide_eq_true_eq,table_get,M.profile_score]
  · rename_i h
    simp [h]

def supports (n : ℕ) : List (Finset (Fin n)) :=
  (List.finRange n).sublists.map List.toFinset

theorem mem_supports (T : Finset (Fin n)) : T ∈ supports n := by
  classical
  let L := (List.finRange n).filter (fun i => i ∈ T)
  exact List.mem_map.mpr ⟨L,List.mem_sublists.mpr (List.filter_sublist ..),by
    ext i; simp [L]⟩

def cuts (S : Finset (Fin n)) : List (Cut n) :=
  (supports n).flatMap (fun T => if S ⊆ T then [] else M.faceCuts T)

theorem cuts_iff (S : Finset (Fin n)) (w : Space n) :
    (∀ c ∈ M.cuts S, c.holds w) ↔ Certificate M.growth S w := by
  rw [← M.slices_iff]
  constructor
  · intro h T miss
    apply (M.faceCuts_iff T w).1
    intro c hc
    exact h c (List.mem_flatMap.mpr ⟨T,mem_supports T,by simpa [miss] using hc⟩)
  · intro h c hc
    obtain ⟨T,_,hc⟩ := List.mem_flatMap.mp hc
    by_cases full : S ⊆ T
    · simp [full] at hc
    · exact (M.faceCuts_iff T w).2 (h T full) c (by simpa [full] using hc)

end Model
end Maths.LotkaVolterraRelayReduction.BoundaryWeightSearch
