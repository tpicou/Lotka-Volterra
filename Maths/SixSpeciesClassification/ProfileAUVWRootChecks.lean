import Maths.SixSpeciesClassification.ProfileAUVWThreeFaceMixture

/-! Sound finite tests on the positive-mass supports inside a single rooted component. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWRootChecks
open ProfileAUVWExclusion ProfileAUVWMixtures
noncomputable section
attribute [local instance 2000] Finset.decidableDforallFinset

abbrev Selection := Finset Mask
structure Root where
  vertices : Selection
  gains : Fin 6 → Selection
  nonpositive35 : Bool

def fits (a : Selection) (r : Route) : Bool :=
  decide (a ⊆ allowed r ∧ (∀ b : Fin 4, (b = 1 ∧ r = .source35) ∨
    (a ∩ blocks r b).Nonempty) ∧ (r = .pair → 23 ∈ a))

theorem matches_of_fits {p : Parameters} (L : Law p) (a : Selection)
    (ha : ∀ s, s ∈ a ↔ 0 < L.w s) (r : Route) (hf : fits a r = true) : Matches L r := by
  obtain ⟨sub,groups,pair⟩ := of_decide_eq_true hf
  refine ⟨fun s h => sub ((ha s).mpr h),?_,?_⟩
  · intro b required
    rcases groups b with exception | hit
    · exact False.elim (required.elim (fun h => h exception.1) (fun h => h exception.2))
    · obtain ⟨s,hs⟩ := hit
      obtain ⟨hsA,hsB⟩ := Finset.mem_inter.mp hs
      exact ((ha s).mp hsA).trans_le (Finset.single_le_sum (fun j _ => L.nonneg j) hsB)
  · exact fun hr => (ha _).mp (pair hr)

def positiveRow (root : Root) (a : Selection) : Bool :=
  decide (∃ i : Fin 6, (a ∩ root.gains i).Nonempty ∧
    ∀ s ∈ a, resident s i = true ∨ s ∈ root.gains i)

/-! When face 35 is present, rows 2 and 5 order the populations at every
other resident-5 face with nonnegative growth in row 2. Row 1 then invades
wherever it is absent, including when the growth at 35 in row 2 is zero. -/
theorem source35_gain {p : Parameters} (hp : Positive p) (L : Law p)
    (hA : 0 < L.w 35) (loss : growth p (L.x 35) 2 ≤ 0) (s : Mask) (hs : 0 < L.w s)
    (out1 : resident s 1 = false) (in5 : resident s 5 = true)
    (gain2 : 0 ≤ growth p (L.x s) 2) : 0 < growth p (L.x s) 1 := by
  let A := L.x 35
  let X := L.x s
  have a1 : 0 < A 1 := (L.present 35 hA 1 (by decide)).1
  have a2 : A 2 = 0 := L.absent 35 hA 2 (by decide)
  have a3 : A 3 = 0 := L.absent 35 hA 3 (by decide)
  have a4 : A 4 = 0 := L.absent 35 hA 4 (by decide)
  have r1 : growth p A 1 = 0 := (L.present 35 hA 1 (by decide)).2
  have r5 : growth p A 5 = 0 := (L.present 35 hA 5 (by decide)).2
  have x1 : X 1 = 0 := L.absent s hs 1 out1
  have rX5 : growth p X 5 = 0 := (L.present s hs 5 in5).2
  have xn (i : Fin 6) : 0 ≤ X i := by
    cases h : resident s i with
    | false => exact (L.absent s hs i h).ge
    | true => exact (L.present s hs i h).1.le
  change growth p A 2 ≤ 0 at loss
  change 0 ≤ growth p X 2 at gain2
  change 0 < growth p X 1
  simp only [growth, Matrix.cons_val, a2,a3,a4,x1,mul_zero] at loss gain2 r5 rX5 r1 ⊢
  have z : 0 ≤ X 5 - A 5 := by
    apply (mul_nonneg_iff_of_pos_left hp.g).mp
    linarith only [loss,gain2,xn 2,mul_nonneg hp.f.le (xn 3)]
  have x : 0 ≤ A 0 - X 0 := by
    apply (mul_nonneg_iff_of_pos_left hp.k).mp
    linarith only [r5,rX5,z,mul_nonneg hp.l.le (xn 3),mul_nonneg hp.w (xn 4)]
  linarith only [r1,a1,mul_nonneg hp.d.le x,mul_nonneg hp.e.le (xn 2),mul_nonneg hp.v z]

def extended (root : Root) (a : Selection) : Root :=
  { root with gains := fun i =>
      if i = 1 ∧ 35 ∈ a ∧ root.nonpositive35 then
        root.gains i ∪ root.vertices.filter (fun s => resident s 1 = false ∧ resident s 5 = true ∧
          (resident s 2 = true ∨ s ∈ root.gains 2))
      else root.gains i }

def threeFace (root : Root) (a : Selection) : Bool :=
  decide (a ⊆ ProfileAUVWThreeFace.scope ∧ 39 ∈ a ∧ 53 ∈ a ∧
    (a ∩ ProfileAUVWThreeFace.terminals).Nonempty ∧ 39 ∈ root.gains 4 ∧ 53 ∈ root.gains 3)

def accepts (root : Root) (a : Selection) : Bool :=
  positiveRow (extended root a) a || fits a .pool || fits a .pair || fits a .source35 || threeFace root a

theorem accepted_excludes {p : Parameters} (hp : Positive p) (L : Law p)
    (root : Root) (a : Selection) (ha : ∀ s, s ∈ a ↔ 0 < L.w s)
    (guard : ∀ i, ∀ s ∈ a, s ∈ root.gains i → 0 < growth p (L.x s) i)
    (weak : root.nonpositive35 = true → 35 ∈ a → growth p (L.x 35) 2 ≤ 0)
    (checked : accepts root a = true)
    (sat : ∀ i, ∑ s, L.w s * growth p (L.x s) i ≤ 0) : False := by
  have refined (i : Fin 6) (s : Mask) (hs : s ∈ a) (hg : s ∈ (extended root a).gains i) :
      0 < growth p (L.x s) i := by
    simp only [extended] at hg
    split at hg
    · rename_i yes
      obtain ⟨rfl,h35,flag⟩ := yes
      rcases Finset.mem_union.mp hg with old | new
      · exact guard _ s hs old
      obtain ⟨_,h1,h5,h2⟩ := Finset.mem_filter.mp new
      apply source35_gain hp L ((ha _).mp h35) (weak flag h35) s ((ha s).mp hs) h1 h5
      exact h2.elim (fun e => (L.present s ((ha s).mp hs) 2 e).2.ge) (fun e => (guard _ s hs e).le)
    · exact guard i s hs hg
  simp only [accepts, Bool.or_eq_true] at checked
  rcases checked with (((direct | pool) | pair) | last) | ringCase
  · obtain ⟨i,⟨t,ht⟩,every⟩ := of_decide_eq_true direct
    obtain ⟨htA,htG⟩ := Finset.mem_inter.mp ht
    apply (not_lt_of_ge (sat i))
    apply Finset.sum_pos' _ ⟨t,Finset.mem_univ _,mul_pos ((ha t).mp htA) (refined i t htA htG)⟩
    intro s _
    by_cases hs : s ∈ a
    · have hw := (ha s).mp hs
      rcases every s hs with res | gain
      · simp [(L.present s hw i res).2]
      · exact (mul_pos hw (refined i s hs gain)).le
    · have hz := le_antisymm (le_of_not_gt (fun h => hs ((ha s).mpr h))) (L.nonneg s)
      simp [hz]
  · exact matches_excludes hp L .pool (matches_of_fits L a ha _ pool) sat
  · exact matches_excludes hp L .pair (matches_of_fits L a ha _ pair) sat
  · exact matches_excludes hp L .source35 (matches_of_fits L a ha _ last) sat
  · obtain ⟨sub,h39,h53,⟨s,hs⟩,g39,g53⟩ := of_decide_eq_true ringCase
    obtain ⟨hsA,hsT⟩ := Finset.mem_inter.mp hs
    apply ProfileAUVWThreeFace.family_excludes hp L (fun t ht => sub ((ha t).mpr ht))
      ((ha _).mp h39) ((ha _).mp h53)
      (((ha s).mp hsA).trans_le (Finset.single_le_sum (fun j _ => L.nonneg j) hsT))
      (guard _ _ h39 g39) (guard _ _ h53 g53) sat

end
end Maths.SixSpeciesClassification.ProfileAUVWRootChecks
