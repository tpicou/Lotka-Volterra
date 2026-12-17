import Maths.LotkaVolterraSurvivingWeights.RationalConeSearch

/-! Witness-producing strict and weak rational feasibility in the nonnegative orthant. -/
namespace Maths.LotkaVolterraRelayReduction.RationalConeSearch
variable {n : ℕ}

structure Cut (n : ℕ) where
  row : Vec n
  strict : Bool

def Cut.holds (c : Cut n) (w : Space n) : Prop :=
  if c.strict then 0 < form c.row w else 0 ≤ form c.row w

def Cut.check (c : Cut n) (w : Vec n) : Bool :=
  if c.strict then decide (0 < dot c.row w) else decide (0 ≤ dot c.row w)

theorem check_iff (c : Cut n) (w : Vec n) : c.check w ↔ c.holds (cast w) := by
  unfold Cut.check Cut.holds
  rw [form_cast]
  split <;> simp_all

def Fits (C : List (Cut n)) (w : Space n) := (∀ i, 0 ≤ w i) ∧ ∀ c ∈ C, c.holds w

def accepts (C : List (Cut n)) (w : Vec n) : Bool :=
  decide (∀ i, 0 ≤ w i) && C.all (fun c => c.check w)

theorem accepts_iff (C : List (Cut n)) (w : Vec n) : accepts C w ↔ Fits C (cast w) := by
  simp only [accepts,Fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,check_iff,cast]
  constructor <;> rintro ⟨h,k⟩
  · exact ⟨fun i => by exact_mod_cast h i,k⟩
  · exact ⟨fun i => by exact_mod_cast h i,k⟩

def addAll (G : List (Vec n)) : Vec n := G.foldr (· + ·) 0

private theorem score_sum (f : Space n →ₗ[ℝ] ℝ) (G : List (Vec n)) :
    f (cast (addAll G)) = (G.map (fun g => f (cast g))).sum := by
  induction G with
  | nil =>
    change f (cast (0 : Vec n)) = 0
    rw [show cast (0 : Vec n) = 0 by ext; simp [cast], map_zero]
  | cons g G ih =>
    have add : cast (g + addAll G) = cast g + cast (addAll G) := by ext; simp [cast]
    change f (cast (g + addAll G)) = _
    simp [add,map_add,ih]

private theorem aggregate_complete (C : List (Cut n)) {w : Space n} (h : Fits C w) :
    Fits C (cast (addAll (rays n (C.map Cut.row)))) := by
  let G := rays n (C.map Cut.row)
  have cover : Covers G w := rays_cover _ w h.1 (by
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have v := h.2 c hc
    unfold Cut.holds at v
    split at v
    · exact v.le
    · exact v)
  have nonneg (f : Space n →ₗ[ℝ] ℝ) (hf : ∀ g ∈ G, 0 ≤ f (cast g)) : 0 ≤ f (cast (addAll G)) := by
    rw [score_sum]; exact List.sum_nonneg (by simpa using hf)
  refine ⟨fun i => nonneg (LinearMap.proj i) (fun g hg => (rays_valid _ g hg).1 i), ?_⟩
  intro c hc
  have weak (g) (hg : g ∈ G) := (rays_valid _ g hg).2 c.row (List.mem_map.mpr ⟨c,hc,rfl⟩)
  unfold Cut.holds
  split
  · rename_i strict
    have pos : 0 < form c.row w := by simpa [Cut.holds,strict] using h.2 c hc
    have exists_pos : ∃ g ∈ G, 0 < form c.row (cast g) := by
      by_contra! neg
      have hneg := cover (-form c.row) (fun g hg => by simpa using neg g hg)
      exact not_le_of_gt pos (by simpa using hneg)
    obtain ⟨g,hg,hpos⟩ := exists_pos
    rw [score_sum]
    exact hpos.trans_le (List.single_le_sum (by simpa using weak) _
      (List.mem_map.mpr ⟨g,hg,rfl⟩))
  · exact nonneg _ weak

/-- Try small integral weights first so successful certificates are easier to read. -/
def small : (n : ℕ) → List (Vec n)
  | 0 => [Fin.elim0]
  | n+1 => ([0,1,2] : List ℚ).flatMap (fun a => (small n).map (Fin.cons a))

def solve (C : List (Cut n)) : Option (Vec n) :=
  match (small n).find? (accepts C) with
  | some q => some q
  | none =>
    let q := addAll (rays n (C.map Cut.row))
    if accepts C q then some q else none

theorem solve_sound (C : List (Cut n)) {q : Vec n} (out : solve C = some q) :
    Fits C (cast q) := by
  unfold solve at out
  split at out
  · rename_i v eq
    cases out
    exact (accepts_iff _ _).mp (List.find?_some eq)
  · dsimp only at out
    split at out
    · rename_i ok
      cases out
      exact (accepts_iff _ _).mp ok
    · contradiction

/-- Failure excludes even irrational real solutions. -/
theorem solve_none_iff (C : List (Cut n)) : solve C = none ↔ ¬ ∃ w : Space n, Fits C w := by
  constructor
  · intro out ⟨w,hw⟩
    unfold solve at out
    split at out
    · contradiction
    · have ok := (accepts_iff _ _).mpr (aggregate_complete C hw)
      simp [ok] at out
  · intro no
    cases h : solve C with
    | none => rfl
    | some q => exact (no ⟨_,solve_sound C h⟩).elim

end Maths.LotkaVolterraRelayReduction.RationalConeSearch
