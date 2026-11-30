import Maths.Counterexample.Certificate
import Mathlib.Data.Rat.Cast.Order

/-! Exact equilibrium and invasion-graph cross-check on the face with
species 3 absent. The five mask bits represent species 1, 2, 4, 5 and 6
in that order. The candidate points below are certified by solving the
resident equations over the reals, including the infeasible supports. -/
namespace Maths.Counterexample.InvasionGraph

abbrev Mask := Fin 32
abbrev RationalState := Fin 6 → ℚ

def member (m : Mask) : Fin 6 → Bool :=
  ![m.val.testBit 0, m.val.testBit 1, false, m.val.testBit 2, m.val.testBit 3, m.val.testBit 4]

private def pointTable : ℕ → RationalState
  | 0 => ![0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 0, 0]
  | 2 => ![0, 3/2, 0, 0, 0, 0]
  | 3 => ![5/4, 1/4, 0, 0, 0, 0]
  | 4 => ![0, 0, 0, 1, 0, 0]
  | 5 => ![1, 0, 0, 1, 0, 0]
  | 6 => ![0, 15/2, 0, 1, 0, 0]
  | 7 => ![17/4, 13/4, 0, 1, 0, 0]
  | 8 => ![0, 0, 0, 0, -3, 0]
  | 9 => ![1, 0, 0, 0, -3, 0]
  | 10 => ![0, 3/2, 0, 0, -3, 0]
  | 11 => ![5/4, 1/4, 0, 0, -3, 0]
  | 12 => ![0, 0, 0, 73, -3, 0]
  | 13 => ![1, 0, 0, 73, -3, 0]
  | 14 => ![0, 879/2, 0, 73, -3, 0]
  | 15 => ![881/4, 877/4, 0, 73, -3, 0]
  | 16 => ![0, 0, 0, 0, 0, 1]
  | 17 => ![1, 0, 0, 0, 0, 1]
  | 18 => ![0, 3/2, 0, 0, 0, 19]
  | 19 => ![5/4, 1/4, 0, 0, 0, 4]
  | 20 => ![0, 0, 0, 1, 0, 1]
  | 21 => ![1, 0, 0, 1, 0, 1]
  | 22 => ![0, 15/2, 0, 1, 0, 91]
  | 23 => ![17/4, 13/4, 0, 1, 0, 40]
  | 24 => ![0, 0, 0, 0, -2, 1]
  | 25 => ![1, 0, 0, 0, -2, 1]
  | 26 => ![0, 3/2, 0, 0, 16, 19]
  | 27 => ![5/4, 1/4, 0, 0, 1, 4]
  | 28 => ![0, 0, 0, 49, -2, 1]
  | 29 => ![1, 0, 0, 49, -2, 1]
  | 30 => ![0, 591/3458, 0, -383/1729, 88/1729, 5275/1729]
  | _ => ![4049/3460, 589/3460, 0, -23/865, 37/865, 2632/865]

def point (m : Mask) : RationalState := pointTable m.val

def rate (p : RationalState) : RationalState :=
  ![1-p 0+p 1+2*p 2, 3-2*p 0-2*p 1+12*p 3, 3-p 0-p 2,
    1-p 3-24*p 4, -3-p 4+p 5, 1+12*p 1-p 5]

def Feasible (m : Mask) : Prop := ∀ i, member m i = true → 0 < point m i
instance (m : Mask) : Decidable (Feasible m) := by unfold Feasible; infer_instance

/-- The invasion criterion tests signs at the source on gained species and
at the target on lost species, as in the supplementary graph. -/
def Edge (s t : Mask) : Prop :=
  Feasible s ∧ Feasible t ∧ s ≠ t ∧
    (∀ i, member t i = true → member s i = false → 0 < rate (point s) i) ∧
    (∀ i, member s i = true → member t i = false → rate (point t) i < 0)

instance (s t : Mask) : Decidable (Edge s t) := by unfold Edge; infer_instance

def vertices : List Mask := (List.finRange 32).filter (fun m => decide (Feasible m))

def edges : List (Mask × Mask) := (List.finRange 32).flatMap fun s =>
  ((List.finRange 32).filter (fun t => decide (Edge s t))).map (fun t => (s,t))

def rank (m : Mask) : ℕ := ![0, 1, 2, 5, 3, 6, 7, 11, 18, 18, 18, 18, 18, 18, 18, 18, 4, 8, 9, 12, 10, 13, 14, 16, 18, 18, 15, 17, 18, 18, 18, 18] m

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem vertex_count : vertices.length = 18 := by decide +kernel
theorem edge_count : edges.length = 72 := by decide +kernel
theorem edge_increases : ∀ s t : Mask, Edge s t → rank s < rank t := by decide +kernel

theorem vertex_membership (m : Mask) : m ∈ vertices ↔ Feasible m := by simp [vertices]
theorem edge_membership (s t : Mask) : (s,t) ∈ edges ↔ Edge s t := by simp [edges]
theorem no_duplicates : vertices.Nodup ∧ edges.Nodup := by decide +kernel

theorem path_increases {s t : Mask} (h : Relation.TransGen Edge s t) : rank s < rank t := by
  induction h with
  | single h => exact edge_increases _ _ h
  | tail _ h ih => exact ih.trans (edge_increases _ _ h)

/-- No nonempty directed path returns to its starting vertex. -/
theorem acyclic (s : Mask) : ¬ Relation.TransGen Edge s s :=
  fun h => (Nat.lt_irrefl _) (path_increases h)

theorem full_face_infeasible : ¬ Feasible 31 ∧ point 31 3 = -23/865 := by decide +kernel

theorem absent_rates_nonzero : ∀ m : Mask, Feasible m →
    ∀ i : Fin 6, i ≠ 2 → member m i = false → rate (point m) i ≠ 0 := by decide +kernel

private theorem plane_certificate : ∀ (m : Mask) (i : Fin 6),
    if member m i then rate (point m) i = 0 else point m i = 0 := by decide +kernel

noncomputable def liftPoint (m : Mask) : State := fun i => (point m i : ℝ)

theorem growth_lift (m : Mask) (i : Fin 6) : growth (liftPoint m) i = (rate (point m) i : ℝ) := by
  fin_cases i <;> simp [growth,rate,liftPoint]

/-- The six linear support equations determine one vector over the reals
for each of the 32 candidate supports. -/
theorem unique_on_plane (m : Mask) (x : State)
    (hx : ∀ i, if member m i then growth x i = 0 else x i = 0) : x = liftPoint m := by
  obtain ⟨a,b,c,d,e,f⟩ : (if member m 0 then growth x 0 = 0 else x 0 = 0) ∧
      (if member m 1 then growth x 1 = 0 else x 1 = 0) ∧
      (if member m 2 then growth x 2 = 0 else x 2 = 0) ∧
      (if member m 3 then growth x 3 = 0 else x 3 = 0) ∧
      (if member m 4 then growth x 4 = 0 else x 4 = 0) ∧
      (if member m 5 then growth x 5 = 0 else x 5 = 0) :=
    ⟨hx 0,hx 1,hx 2,hx 3,hx 4,hx 5⟩
  clear hx
  funext i
  fin_cases m <;>
    norm_num [member,Nat.testBit,growth] at a b c d e f <;>
    fin_cases i <;> norm_num [liftPoint,point,pointTable] <;>
    linarith only [a,b,c,d,e,f]

private theorem mask_complete : ∀ a b c d e : Bool, ∃ m : Mask,
    member m = ![a,b,false,c,d,e] := by decide

/-- The computed vertices are exactly the nonnegative real equilibria in
the hard face, with the zero equilibrium included. -/
theorem equilibria_iff (x : State) :
    (0 ≤ x ∧ x 2 = 0 ∧ field x = 0) ↔ ∃ m : Mask, Feasible m ∧ x = liftPoint m := by
  classical
  constructor
  · rintro ⟨hn,h2,he⟩
    obtain ⟨m,hm⟩ := mask_complete (decide (0<x 0)) (decide (0<x 1))
      (decide (0<x 3)) (decide (0<x 4)) (decide (0<x 5))
    have hs (i : Fin 6) : member m i = true ↔ 0 < x i := by
      rw [hm]
      fin_cases i <;> simp [h2]
    have hu := unique_on_plane m x (by
      intro i
      split
      · rename_i h
        have hmul := congrFun he i
        exact (mul_eq_zero.mp (show x i * growth x i = 0 from hmul)).resolve_left ((hs i).mp h).ne'
      · rename_i h
        exact le_antisymm (le_of_not_gt (fun hp => h ((hs i).mpr hp))) (hn i))
    refine ⟨m,fun i hi => ?_,hu⟩
    have hp := (hs i).mp hi
    rw [hu] at hp
    change 0 < (point m i : ℝ) at hp
    exact_mod_cast hp
  · rintro ⟨m,hf,rfl⟩
    have hrows := plane_certificate m
    have absent (i : Fin 6) (h : member m i = false) : liftPoint m i = 0 := by
      have hq : point m i = 0 := by simpa [h] using hrows i
      simp [liftPoint,hq]
    refine ⟨fun i => ?_,absent 2 rfl,?_⟩
    · cases h : member m i with
      | false => exact (absent i h).ge
      | true =>
        change (0:ℝ) ≤ (point m i : ℝ)
        exact_mod_cast (hf i h).le
    · funext i
      cases h : member m i with
      | false => simp [field,absent i h]
      | true =>
        have hq : rate (point m) i = 0 := by simpa [h] using hrows i
        simp [field,growth_lift,hq]

private theorem feasible_signs {m : Mask} (h : Feasible m) (i : Fin 6) :
    (member m i = true ↔ 0 < liftPoint m i) ∧ (member m i = false ↔ liftPoint m i = 0) := by
  cases hi : member m i with
  | false =>
    have hzero : point m i = 0 := by simpa [hi] using plane_certificate m i
    simp [liftPoint,hzero]
  | true =>
    have hp : 0 < liftPoint m i := by change (0:ℝ) < (point m i : ℝ); exact_mod_cast h i hi
    simp [hp,hp.ne']

private theorem distinct_points (s t : Mask) (hs : Feasible s) (ht : Feasible t)
    (h : liftPoint s = liftPoint t) : s = t := by
  have huniq : ∀ a b : Mask, member a = member b → a = b := by decide
  apply huniq
  funext i
  have he : member s i = true ↔ member t i = true := by
    rw [(feasible_signs hs i).1,(feasible_signs ht i).1,h]
  cases hd : member s i <;> cases hd' : member t i <;> simp_all

/-- On nonnegative equilibria, this is the invasion-graph rule directly
in terms of zero coordinates and of the actual real per-capita field. -/
def RealEdge (x y : State) : Prop :=
  x ≠ y ∧ (∀ i, 0 < y i → x i = 0 → 0 < growth x i) ∧
    (∀ i, 0 < x i → y i = 0 → growth y i < 0)

theorem real_edge_iff (s t : Mask) (hs : Feasible s) (ht : Feasible t) :
    RealEdge (liftPoint s) (liftPoint t) ↔ Edge s t := by
  constructor
  · rintro ⟨hne,hgain,hloss⟩
    refine ⟨hs,ht,fun he => hne (congrArg liftPoint he),fun i hi hj => ?_,fun i hi hj => ?_⟩
    · have h := hgain i ((feasible_signs ht i).1.mp hi) ((feasible_signs hs i).2.mp hj)
      rw [growth_lift] at h
      exact_mod_cast h
    · have h := hloss i ((feasible_signs hs i).1.mp hi) ((feasible_signs ht i).2.mp hj)
      rw [growth_lift] at h
      exact_mod_cast h
  · rintro ⟨_,_,hne,hgain,hloss⟩
    refine ⟨fun h => hne (distinct_points s t hs ht h),fun i hi hj => ?_,fun i hi hj => ?_⟩
    · rw [growth_lift]
      exact_mod_cast hgain i ((feasible_signs ht i).1.mpr hi) ((feasible_signs hs i).2.mpr hj)
    · rw [growth_lift]
      exact_mod_cast hloss i ((feasible_signs hs i).1.mpr hi) ((feasible_signs ht i).2.mpr hj)

end Maths.Counterexample.InvasionGraph
