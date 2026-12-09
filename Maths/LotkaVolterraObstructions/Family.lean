import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The explicit Lotka–Volterra field with five core species and any number of relays. -/
namespace RelayChain.Family
noncomputable section

abbrev Species (m : ℕ) := Fin 5 ⊕ Fin m
abbrev State (m : ℕ) := Species m → ℝ
abbrev Core := Fin 5 → ℝ

/-- Loop-first labels are 2, the relays in path order, 5, 4; the remaining
species are 1 and 3. Core indices appearing in the definitions are zero-based. -/
def toLoop {m : ℕ} : Species m → Fin (m+3) ⊕ Fin 2
  | .inl j =>
    ![.inr 0, .inl 0, .inr 1, .inl (Fin.last (m+2)), .inl ⟨m+1, by omega⟩] j
  | .inr j => .inl ⟨j.val+1, by omega⟩

def fromLoop {m : ℕ} : Fin (m+3) ⊕ Fin 2 → Species m
  | .inr j => ![.inl 0, .inl 2] j
  | .inl j =>
    if h₀ : j.val = 0 then .inl 1
    else if h : j.val ≤ m then .inr ⟨j.val-1, by omega⟩
    else if j.val = m+1 then .inl 4 else .inl 3

def loopEquiv (m : ℕ) : Species m ≃ Fin (m+3) ⊕ Fin 2 where
  toFun := toLoop
  invFun := fromLoop
  left_inv := by
    intro i
    cases i with
    | inl c => fin_cases c <;> simp [toLoop, fromLoop]
    | inr j =>
      have h : j.val+1 ≤ m := j.isLt
      simp [toLoop, fromLoop, h]
  right_inv := by
    intro i
    cases i with
    | inr c => fin_cases c <;> rfl
    | inl j =>
      by_cases h₀ : j.val = 0
      · simp [fromLoop, toLoop, Fin.ext_iff, h₀]
      · by_cases h₁ : j.val ≤ m
        · simp [fromLoop, h₀, h₁, toLoop, Fin.ext_iff]
          omega
        · by_cases h₂ : j.val = m+1
          · simp [fromLoop, h₂, toLoop, Fin.ext_iff]
          · simp [fromLoop, h₀, h₁, h₂, toLoop, Fin.ext_iff]
            omega

/-- Position zero is the virtual input 12*x₂. Position i+1 is relay i. -/
def entry {m : ℕ} (x : State m) : Fin (m+1) → ℝ :=
  Fin.cases (12 * x (.inl 1)) (fun i => x (.inr i))

/-- Core rows evaluated at the net input in the fifth row. -/
def coreRates (c : Core) (feedback : ℝ) : Core :=
  ![1-c 0+c 1+2*c 2, 3-2*c 0-2*c 1+12*c 3, 3-c 0-c 2,
    1-c 3-24*c 4, feedback-c 4]

def rate {m : ℕ} (x : State m) : State m
  | .inl i => coreRates (fun j => x (.inl j)) (entry x (Fin.last m) - ((m : ℝ)+2)) i
  | .inr i => 1 + entry x i.castSucc - x (.inr i)

def field {m : ℕ} (x : State m) : State m := fun i => x i * rate x i

/-- The finite sum of relay rates cancels the terminal input in row five. -/
theorem effectiveRate {m : ℕ} (x : State m) :
    rate x (.inl 4) + ∑ j : Fin m, rate x (.inr j) = -2 + 12*x (.inl 1) - x (.inl 4) := by
  have h := (Fin.sum_univ_castSucc (entry x)).symm.trans (Fin.sum_univ_succ (entry x))
  change (∑ j : Fin m, entry x j.castSucc) + entry x (Fin.last m) =
    12*x (.inl 1) + ∑ j : Fin m, x (.inr j) at h
  change (entry x (Fin.last m) - ((m : ℝ)+2) - x (.inl 4)) +
    (∑ j : Fin m, (1 + entry x j.castSucc - x (.inr j))) = _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

theorem hardFaceCancellation {m : ℕ} (x : State m) (hx : x (.inl 2) = 0) :
    144*rate x (.inl 0) - 72*rate x (.inl 1) + rate x (.inl 3)
    - 24*(rate x (.inl 4) + ∑ j : Fin m, rate x (.inr j)) = -23-865*x (.inl 3) := by
  rw [effectiveRate]
  norm_num [rate, coreRates, hx]
  ring

/-- A sparse integer row, with the source species indexing its entries. -/
def spike {m : ℕ} (i : Species m) (a : ℤ) : Species m → ℤ :=
  fun j => if i = j then a else 0

def entryRow {m : ℕ} : Fin (m+1) → Species m → ℤ :=
  Fin.cases (spike (.inl 1) 12) (fun i => spike (.inr i) 1)

/-- Integer coefficients in recipient-row convention. -/
def interaction {m : ℕ} : Species m → Species m → ℤ
  | .inl i =>
    ![spike (.inl 0) (-1) + spike (.inl 1) 1 + spike (.inl 2) 2,
      spike (.inl 0) (-2) + spike (.inl 1) (-2) + spike (.inl 3) 12,
      spike (.inl 0) (-1) + spike (.inl 2) (-1),
      spike (.inl 3) (-1) + spike (.inl 4) (-24),
      entryRow (Fin.last m) + spike (.inl 4) (-1)] i
  | .inr i => entryRow i.castSucc + spike (.inr i) (-1)

def intrinsic (m : ℕ) : Species m → ℤ
  | .inl i => ![1,3,3,1,-((m : ℤ)+2)] i
  | .inr _ => 1

private def evalRow {m : ℕ} (a : Species m → ℤ) (x : State m) : ℝ :=
  ∑ i, (a i : ℝ) * x i

private theorem eval_spike {m : ℕ} (i : Species m) (a : ℤ) (x : State m) :
    evalRow (spike i a) x = (a : ℝ) * x i := by
  simp [evalRow, spike, ite_mul]

private theorem eval_add {m : ℕ} (a b : Species m → ℤ) (x : State m) :
    evalRow (a+b) x = evalRow a x + evalRow b x := by
  simp [evalRow, add_mul, Finset.sum_add_distrib]

private theorem eval_entry {m : ℕ} (j : Fin (m+1)) (x : State m) :
    evalRow (entryRow j) x = entry x j := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [entry, entryRow, eval_spike]

theorem rate_matrix {m : ℕ} (x : State m) (i : Species m) :
    rate x i = intrinsic m i + ∑ j, (interaction i j : ℝ) * x j := by
  change rate x i = (intrinsic m i : ℝ) + evalRow (interaction i) x
  cases i with
  | inl j =>
    fin_cases j <;> norm_num [rate, coreRates, intrinsic, interaction, eval_add,
      eval_entry, eval_spike] <;> ring
  | inr j =>
    simp [rate, intrinsic, interaction, eval_add, eval_spike, eval_entry]
    ring

private theorem entryRow_fifth {m : ℕ} (i : Fin (m+1)) : entryRow i (.inl 4) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [entryRow, spike]

private theorem preceding_not_self {m : ℕ} (i : Fin m) :
    entryRow i.castSucc (.inr i) = 0 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change spike (.inr j.castSucc) 1 (.inr j.succ) = 0
      simp [spike, Fin.ext_iff]

theorem negative_diagonal {m : ℕ} (i : Species m) : interaction i i < 0 := by
  cases i with
  | inl j => fin_cases j <;> norm_num [interaction, spike, entryRow_fifth]
  | inr j => simp [interaction, preceding_not_self, spike]

/-- Source at a position in the directed path from species 2 to species 5. -/
def predecessor {m : ℕ} : Fin (m+1) → Species m :=
  Fin.cases (.inl 1) (fun j => .inr j)

/-- Positive arcs of the host, specified directly by source and target.
The fifth core row and the relay rows are the consecutive positive path arrows. -/
def positiveEdge {m : ℕ} (source : Species m) : Species m → Prop
  | .inl i => ![source = .inl 1 ∨ source = .inl 2, source = .inl 3,
    False, False, source = predecessor (Fin.last m)] i
  | .inr j => source = predecessor j.castSucc

/-- The three negative off-diagonal arrows are 1→2, 1→3 and 5→4. -/
def negativeEdge {m : ℕ} (source : Species m) : Species m → Prop
  | .inl i => ![False, source = .inl 0, source = .inl 0, source = .inl 4, False] i
  | .inr _ => False

private theorem entryRow_sign {m : ℕ} (k : Fin (m+1)) (source : Species m) :
    (0 < entryRow k source ↔ source = predecessor k) ∧ 0 ≤ entryRow k source := by
  refine Fin.cases ?_ (fun j => ?_) k <;>
    simp only [entryRow, predecessor, Fin.cases_zero, Fin.cases_succ, spike] <;>
    split <;> simp_all [eq_comm]

/-- Both signs of every off-diagonal entry agree with the specified host. -/
theorem interaction_edge_sign {m : ℕ} (source target : Species m) (hne : target ≠ source) :
    (0 < interaction target source ↔ positiveEdge source target) ∧
    (interaction target source < 0 ↔ negativeEdge source target) := by
  cases target with
  | inr j =>
    simpa [interaction, spike, hne, positiveEdge, negativeEdge] using
      And.intro (entryRow_sign j.castSucc source).1 (not_lt.mpr (entryRow_sign j.castSucc source).2)
  | inl i =>
    by_cases hf : i = 4
    · subst i
      change (0 < entryRow (Fin.last m) source + spike (.inl 4) (-1) source ↔ _) ∧
        (entryRow (Fin.last m) source + spike (.inl 4) (-1) source < 0 ↔ False)
      simpa [spike, hne, positiveEdge] using entryRow_sign (Fin.last m) source
    · cases source with
      | inr j => fin_cases i <;> simp_all [interaction, spike, positiveEdge, negativeEdge]
      | inl j => fin_cases i <;> fin_cases j <;>
          norm_num [interaction, spike, positiveEdge, negativeEdge] at *

theorem interaction_ne_zero_iff {m : ℕ} (source target : Species m) (hne : target ≠ source) :
    interaction target source ≠ 0 ↔ positiveEdge source target ∨ negativeEdge source target := by
  obtain ⟨hp, hn⟩ := interaction_edge_sign source target hne
  rw [← hp, ← hn]
  omega

/-- Reachability below excludes diagonal entries from the directed graph. -/
def Arc {m : ℕ} (source target : Species m) : Prop :=
  target ≠ source ∧ interaction target source ≠ 0

private theorem arc_of_host_edge {m : ℕ} {s t : Species m} (hne : t ≠ s)
    (h : positiveEdge s t ∨ negativeEdge s t) : Arc s t :=
  ⟨hne, (interaction_ne_zero_iff s t hne).mpr h⟩

private theorem path_step {m : ℕ} (i : Fin m) :
    Arc (predecessor i.castSucc) (predecessor i.succ) := by
  change Arc (predecessor i.castSucc) (.inr i)
  have h : Sum.inr i ≠ predecessor i.castSucc := by
    intro h
    have hp := (entryRow_sign i.castSucc (.inr i)).1.mpr h
    simp [preceding_not_self] at hp
  exact arc_of_host_edge h (Or.inl rfl)

private theorem path_end (m : ℕ) : Arc (predecessor (Fin.last m)) (.inl 4) := by
  have h : Sum.inl 4 ≠ predecessor (Fin.last m) := by
    intro h
    have hp := (entryRow_sign (Fin.last m) (.inl 4)).1.mpr h
    simp [entryRow_fifth] at hp
  exact arc_of_host_edge h (Or.inl rfl)

private theorem start_to_path {m : ℕ} (j : Fin (m+1)) :
    Relation.ReflTransGen Arc (.inl 1) (predecessor j) := by
  refine Fin.induction ?_ (fun i ih => ih.tail (path_step i)) j
  exact .refl

private theorem path_to_end {m : ℕ} (j : Fin (m+1)) :
    Relation.ReflTransGen Arc (predecessor j) (.inl 4) := by
  refine Fin.reverseInduction (.single (path_end m)) (fun i ih => ?_) j
  exact Relation.ReflTransGen.head (path_step i) ih

/-- Every actual species reaches every other along nonzero off-diagonal arrows. -/
theorem strongly_connected {m : ℕ} (source target : Species m) :
    Relation.ReflTransGen Arc source target := by
  let R := @Arc m
  have a21 : R (.inl 1) (.inl 0) := arc_of_host_edge (by norm_num) (Or.inl (Or.inl rfl))
  have a12 : R (.inl 0) (.inl 1) := arc_of_host_edge (by norm_num) (Or.inr rfl)
  have a13 : R (.inl 0) (.inl 2) := arc_of_host_edge (by norm_num) (Or.inr rfl)
  have a31 : R (.inl 2) (.inl 0) := arc_of_host_edge (by norm_num) (Or.inl (Or.inr rfl))
  have a54 : R (.inl 4) (.inl 3) := arc_of_host_edge (by norm_num) (Or.inr rfl)
  have a42 : R (.inl 3) (.inl 1) := arc_of_host_edge (by norm_num) (Or.inl rfl)
  have r25 : Relation.ReflTransGen R (.inl 1) (.inl 4) := path_to_end (0 : Fin (m+1))
  have r52 : Relation.ReflTransGen R (.inl 4) (.inl 1) :=
    (Relation.ReflTransGen.single a54).tail a42
  have hub (i : Species m) : Relation.ReflTransGen R (.inl 1) i ∧
      Relation.ReflTransGen R i (.inl 1) := by
    cases i with
    | inl j =>
      fin_cases j
      · exact ⟨.single a21, .single a12⟩
      · exact ⟨.refl, .refl⟩
      · exact ⟨(Relation.ReflTransGen.single a21).tail a13,
          (Relation.ReflTransGen.single a31).tail a12⟩
      · exact ⟨r25.tail a54, .single a42⟩
      · exact ⟨r25, r52⟩
    | inr j => exact ⟨start_to_path j.succ, (path_to_end j.succ).trans r52⟩
  exact (hub source).2.trans (hub target).1

/-- A topological ordering of the subgraph consisting only of positive arrows. -/
def positiveRank {m : ℕ} : Species m → ℕ
  | .inl i => ![m+4,1,0,0,m+2] i
  | .inr i => i.val+2

private theorem rank_predecessor {m : ℕ} (j : Fin (m+1)) :
    positiveRank (predecessor j) = j.val+1 := by
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

theorem rank_increases {m : ℕ} {s t : Species m} (hp : positiveEdge s t) :
    positiveRank s < positiveRank t := by
  cases t with
  | inr j =>
    change s = predecessor j.castSucc at hp
    rw [hp, rank_predecessor]
    change j.val + 1 < j.val + 2
    omega
  | inl j =>
    fin_cases j
    · change s = .inl 1 ∨ s = .inl 2 at hp
      obtain rfl | rfl := hp <;> simp [positiveRank]
    · change s = .inl 3 at hp
      subst s
      norm_num [positiveRank]
    · exact False.elim hp
    · exact False.elim hp
    · change s = predecessor (Fin.last m) at hp
      rw [hp, rank_predecessor]
      change m+1 < m+2
      omega

private theorem predecessor_ne {m : ℕ} (j : Fin (m+1)) (c : Fin 5) (h : c ≠ 1) :
    predecessor j ≠ .inl c := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [predecessor, Ne.symm h]

private theorem deterministic_core {m : ℕ} (s t : Species m) (h : Arc s t) :
    (s = .inl 2 → t = .inl 0) ∧ (s = .inl 3 → t = .inl 1) := by
  obtain ⟨hne, hnz⟩ := h
  have hedge := (interaction_ne_zero_iff s t hne).mp hnz
  have h₂ (k : Fin (m+1)) : Sum.inl 2 ≠ predecessor k := (predecessor_ne k 2 (by decide)).symm
  have h₃ (k : Fin (m+1)) : Sum.inl 3 ≠ predecessor k := (predecessor_ne k 3 (by decide)).symm
  constructor <;> rintro rfl
  all_goals cases t with
    | inr j => simp_all [positiveEdge, negativeEdge]
    | inl j =>
      fin_cases j <;> simp_all [positiveEdge, negativeEdge]

private theorem negative_cases {m : ℕ} {s t : Species m} (h : negativeEdge s t) :
    (s = .inl 0 ∧ (t = .inl 1 ∨ t = .inl 2)) ∨ (s = .inl 4 ∧ t = .inl 3) := by
  cases t with
  | inr j => exact False.elim h
  | inl j =>
    fin_cases j <;> simp_all [negativeEdge]

/-- A simple directed cycle is a single orbit of a successor permutation on
finitely many positions, labelled by distinct species. Its nonzero arrows
have exactly one negative coefficient. -/
theorem exactly_one_negative_on_cycle {m : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (v : V ↪ Species m) (next : Equiv.Perm V)
    (oneOrbit : ∀ i j, ∃ n : ℕ, next^[n] i = j)
    (edges : ∀ i, Arc (v i) (v (next i))) :
    ∃! i, interaction (v (next i)) (v i) < 0 := by
  classical
  have hasNeg : ∃ i, interaction (v (next i)) (v i) < 0 := by
    obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => positiveRank (v i)) Finset.univ_nonempty
    refine ⟨i, ?_⟩
    obtain ⟨hne, hnz⟩ := edges i
    by_contra! hn
    have hp := (interaction_edge_sign (v i) (v (next i)) hne).1.mp (lt_of_le_of_ne hn (Ne.symm hnz))
    exact (not_lt_of_ge (hmax (next i) (Finset.mem_univ _))) (rank_increases hp)
  have incompatible (i j : V) (si : v i = .inl 0)
      (ti : v (next i) = .inl 1 ∨ v (next i) = .inl 2)
      (sj : v j = .inl 4) (tj : v (next j) = .inl 3) : False := by
    rcases ti with h₂ | h₃
    · have hreturn := (deterministic_core _ _ (edges (next j))).2 tj
      have hij : i = next j := next.injective (v.injective (h₂.trans hreturn.symm))
      rw [hij, tj] at si
      norm_num at si
    · have hreturn := (deterministic_core _ _ (edges (next i))).1 h₃
      have period : next (next i) = i := v.injective (hreturn.trans si.symm)
      have confined (n : ℕ) : next^[n] i = i ∨ next^[n] i = next i := by
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h
          · exact Or.inr (congrArg next h)
          · exact Or.inl ((congrArg next h).trans period)
      obtain ⟨n, hnj⟩ := oneOrbit i j
      rcases confined n with h | h
      · have hji := hnj.symm.trans h
        rw [hji, si] at sj
        norm_num at sj
      · have hji := hnj.symm.trans h
        rw [hji, h₃] at sj
        norm_num at sj
  obtain ⟨i, hi⟩ := hasNeg
  refine ⟨i, hi, ?_⟩
  intro j hj
  have casesAt (l : V) (hl : interaction (v (next l)) (v l) < 0) :=
    negative_cases ((interaction_edge_sign _ _ (edges l).1).2.mp hl)
  rcases casesAt i hi with ⟨si,ti⟩ | ⟨si,ti⟩ <;> rcases casesAt j hj with ⟨sj,tj⟩ | ⟨sj,tj⟩
  · exact v.injective (sj.trans si.symm)
  · exact (incompatible i j si ti sj tj).elim
  · exact (incompatible j i sj tj si ti).elim
  · exact v.injective (sj.trans si.symm)

/-- All resident relay values at a lifted core equilibrium. -/
def lift (m : ℕ) (c : Core) : State m
  | .inl i => c i
  | .inr i => (i.val : ℝ) + 1 + 12*c 1

theorem entry_lift (m : ℕ) (c : Core) (j : Fin (m+1)) :
    entry (lift m c) j = (j.val : ℝ) + 12*c 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [entry, lift]
  · simp [entry, lift, Fin.val_succ]

theorem rate_lift_core (m : ℕ) (c : Core) (i : Fin 5) :
    rate (lift m c) (.inl i) = coreRates c (12*c 1-2) i := by
  simp only [rate, entry_lift, Fin.val_last, lift]
  congr 1
  ring

theorem rate_lift_relay (m : ℕ) (c : Core) (i : Fin m) :
    rate (lift m c) (.inr i) = 0 := by
  simp only [rate, entry_lift, Fin.val_castSucc, lift]
  ring

def interiorCore : Core := ![24797/10376,1759/10376,6331/10376,1832/10376,356/10376]

def interior (m : ℕ) : State m := lift m interiorCore

theorem interior_pos (m : ℕ) (i : Species m) : 0 < interior m i := by
  cases i with
  | inl j => fin_cases j <;> norm_num [interior, lift, interiorCore]
  | inr j =>
    have h : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
    norm_num [interior, lift, interiorCore]
    linarith

theorem interior_rate_zero (m : ℕ) (i : Species m) : rate (interior m) i = 0 := by
  cases i with
  | inl j =>
    rw [interior, rate_lift_core]
    fin_cases j <;> norm_num [coreRates, interiorCore]
  | inr j => exact rate_lift_relay _ _ _

theorem interior_equilibrium (m : ℕ) : field (interior m) = 0 := by
  funext i
  simp [field, interior_rate_zero]

/-- Nodes A, B, C, E in visiting order. -/
def nodeCore : Fin 4 → Core :=
  ![![7/3,0,2/3,0,0], ![7/3,0,2/3,1,0], ![17/4,13/4,0,1,0], ![5/4,1/4,0,0,1]]

def node (m : ℕ) (s : Fin 4) : State m := lift m (nodeCore s)

def invasionTable : Fin 4 → Core :=
  ![![0,-5/3,0,1,-2], ![0,31/3,0,0,-2], ![0,0,-5/4,0,37], ![0,0,7/4,-23,0]]

theorem node_rate (m : ℕ) (s : Fin 4) (i : Species m) :
    rate (node m s) i = Sum.elim (invasionTable s) (fun _ => 0) i := by
  cases i with
  | inr j => exact rate_lift_relay _ _ _
  | inl j =>
    rw [node, rate_lift_core]
    fin_cases s <;> fin_cases j <;> norm_num [coreRates, nodeCore, invasionTable]

theorem node_equilibrium (m : ℕ) (s : Fin 4) : field (node m s) = 0 := by
  funext i
  simp only [field, node_rate, Pi.zero_apply]
  cases i with
  | inr j => simp
  | inl j => fin_cases s <;> fin_cases j <;> norm_num [node, lift, nodeCore, invasionTable]

theorem node_relay_pos (m : ℕ) (s : Fin 4) (i : Fin m) : 0 < node m s (.inr i) := by
  have h : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  fin_cases s <;> norm_num [node, lift, nodeCore] <;> linarith

theorem node_nonnegative (m : ℕ) (s : Fin 4) (i : Species m) : 0 ≤ node m s i := by
  cases i with
  | inr j => exact (node_relay_pos m s j).le
  | inl j => fin_cases s <;> fin_cases j <;> norm_num [node, lift, nodeCore]

theorem node_rate_zero_iff_resident (m : ℕ) (s : Fin 4) (i : Species m) :
    rate (node m s) i = 0 ↔ 0 < node m s i := by
  rw [node_rate]
  cases i with
  | inr j => simp [node_relay_pos]
  | inl j => fin_cases s <;> fin_cases j <;> norm_num [node, lift, nodeCore, invasionTable]

def invader : Fin 4 → Fin 5 := ![3,1,4,2]

theorem positive_rate_iff (m : ℕ) (s : Fin 4) (i : Species m) :
    0 < rate (node m s) i ↔ i = .inl (invader s) := by
  rw [node_rate]
  cases i with
  | inr j => simp
  | inl j =>
    fin_cases s <;> fin_cases j <;> norm_num [invader, invasionTable]

/-- The four rows use actual per-capita growth at the lifted nodes. -/
def characteristic (m : ℕ) (s j : Fin 4) : ℝ := rate (node m s) (.inl (invader j))

def weights : Fin 4 → ℝ := ![200,17,88,2620]

theorem weights_positive (j : Fin 4) : 0 < weights j := by
  fin_cases j <;> norm_num [weights]

theorem attraction_margins (m : ℕ) (s : Fin 4) :
    (∑ j, characteristic m s j * weights j) = (![-13/3,-1/3,-19,-15] : Fin 4 → ℝ) s := by
  fin_cases s <;> norm_num [characteristic, node_rate, invader, weights, invasionTable,
    Fin.sum_univ_succ]

/-- Hofbauer's strictly negative weights, including the always-resident columns. -/
def attractionWeight {m : ℕ} : Species m → ℝ :=
  Sum.elim (![-1,-17,-2620,-200,-88] : Core) (fun _ => -1)

theorem attractionWeight_negative {m : ℕ} (i : Species m) : attractionWeight i < 0 := by
  cases i with
  | inl j => fin_cases j <;> norm_num [attractionWeight]
  | inr j => norm_num [attractionWeight]

theorem full_attraction_product (m : ℕ) (s : Fin 4) :
    (∑ i : Species m, rate (node m s) i * attractionWeight i) =
      (![13/3,1/3,19,15] : Fin 4 → ℝ) s := by
  rw [Fintype.sum_sum_type]
  fin_cases s <;> norm_num [node_rate, invasionTable, attractionWeight, Fin.sum_univ_succ]

theorem full_attraction_margin (m : ℕ) (s : Fin 4) :
    0 < ∑ i : Species m, rate (node m s) i * attractionWeight i := by
  rw [full_attraction_product]
  fin_cases s <;> norm_num

end
end RelayChain.Family

#print axioms RelayChain.Family.interior_equilibrium
#print axioms RelayChain.Family.node_equilibrium
#print axioms RelayChain.Family.attraction_margins
