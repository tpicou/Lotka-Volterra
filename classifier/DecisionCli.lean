import Maths.SixSpeciesClassification.GraphDecision

/-! Decision and input contract for six-species qualitative permanence.
Rows index recipients. Columns index sources. The five slashes occupy
zero-based positions 6, 13, 20, 27 and 34. -/

namespace LVDecision
open Maths.Counterexample Maths.SixSpeciesClassification
open GraphDecision (Input)

def cell (s : String) (i j : Fin 6) : Option Char :=
  s.toList[7 * i.val + j.val]?

/-- Exact grammar over characters, with one sign in each matrix position. -/
def Valid (s : String) : Prop :=
  s.toList.length = 41 ∧
  (∀ k : Fin 5, s.toList[7 * k.val + 6]? = some '/') ∧
  (∀ i j, cell s i j = some '-' ∨ cell s i j = some '0' ∨ cell s i j = some '+') ∧
  (∀ i, cell s i i = some '-')

instance (s : String) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

def matrix (s : String) : Input := fun i j =>
  match cell s i j with
  | some '-' => -1
  | some '+' => 1
  | _ => 0

def parse (s : String) : Option Input :=
  if Valid s then some (matrix s) else none

/-- A mathematical verdict is available only for well-formed inputs. -/
def classify (s : String) : Option Bool :=
  (parse s).map GraphDecision.accepts

theorem parse_iff (s : String) (B : Input) :
    parse s = some B ↔ Valid s ∧ matrix s = B := by
  by_cases h : Valid s <;> simp [parse, h]

theorem malformed_iff (s : String) : classify s = none ↔ ¬Valid s := by
  by_cases h : Valid s <;> simp [classify, parse, h]

theorem signs {s : String} {B : Input} (p : parse s = some B) (i j : Fin 6) :
    (B i j = -1 ↔ cell s i j = some '-') ∧
    (B i j = 0 ↔ cell s i j = some '0') ∧
    (B i j = 1 ↔ cell s i j = some '+') := by
  obtain ⟨h,rfl⟩ := (parse_iff s B).mp p
  rcases h.2.2.1 i j with t | t | t <;> simp [matrix, t]

theorem diagonal {s : String} {B : Input} (p : parse s = some B) (i : Fin 6) :
    B i i = -1 :=
  (signs p i i).1.mpr (((parse_iff s B).mp p).1.2.2.2 i)

theorem verdict {s : String} {B : Input} (p : parse s = some B) :
    classify s = some (GraphDecision.accepts B) := by
  simp [classify, p]

theorem graph_correct {s : String} {B : Input} (p : parse s = some B)
    (A : Interaction) (hn : ∀ i, A i i < 0)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    classify s = some true ↔ Criterion (graph A hn) := by
  rw [verdict p, Option.some.injEq, GraphDecision.accepts_iff B A hn hs]

/-- Every matrix with this sign pattern has the required diagonal. -/
theorem valid_diagonal {s : String} {B : Input} (p : parse s = some B)
    (A : Interaction) (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    ∀ i, A i i < 0 := by
  intro i
  apply (hs i i).1.mp
  simp [diagonal p i]

/-- Compose the graph checker with the classification theorem. -/
theorem accepts_iff_of_classification (hc : Classification)
    (B : Input) (A : Interaction) (hn : ∀ i, A i i < 0)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    GraphDecision.accepts B = true ↔ EcologicalPermanence A :=
  (GraphDecision.accepts_iff B A hn hs).trans (hc A hn).symm

theorem positive_of_classification (hc : Classification) {s : String} {B : Input}
    (p : parse s = some B) (A : Interaction)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    classify s = some true ↔ EcologicalPermanence A := by
  rw [verdict p, Option.some.injEq]
  exact accepts_iff_of_classification hc B A (valid_diagonal p A hs) hs

theorem negative_of_classification (hc : Classification) {s : String} {B : Input}
    (p : parse s = some B) (A : Interaction)
    (hs : SameSigns (fun i j => (B i j : ℝ)) A) :
    classify s = some false ↔ ¬EcologicalPermanence A := by
  rw [← positive_of_classification hc p A hs, verdict p]
  cases GraphDecision.accepts B <;> simp

/-- A simultaneous permutation of recipients and sources leaves the verdict unchanged. -/
theorem relabel_accepts (B : Input) (hn : ∀ i, B i i < 0) (σ : Equiv.Perm (Fin 6)) :
    GraphDecision.accepts (fun i j => B (σ i) (σ j)) = GraphDecision.accepts B := by
  let A : Interaction := fun i j => (B i j : ℝ)
  have ha : ∀ i, A i i < 0 := fun i => Int.cast_lt_zero.mpr (hn i)
  have hb : ∀ i, relabel σ A i i < 0 := fun i => ha (σ i)
  apply Bool.eq_iff_iff.mpr
  rw [GraphDecision.accepts_iff _ (relabel σ A) hb (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩),
      GraphDecision.accepts_iff _ A ha (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩)]
  constructor
  · apply criterion_of_embedding
    refine ⟨σ.symm.toEmbedding, fun i j _ => ?_⟩
    change Fin 6 at i j
    change (0 < A i j → 0 < A (σ (σ.symm i)) (σ (σ.symm j))) ∧
      (A i j < 0 → A (σ (σ.symm i)) (σ (σ.symm j)) < 0)
    simp
  · apply criterion_of_embedding
    exact ⟨σ.toEmbedding, fun _ _ _ => ⟨id, id⟩⟩

def message : Option Bool → String
  | none => "invalid input"
  | some true => "qualitatively permanent"
  | some false => "not qualitatively permanent"

def result (args : List String) : Option Bool :=
  match args with
  | [s] => classify s
  | _ => none

theorem result_none_iff (args : List String) :
    result args = none ↔ ¬ ∃ s, args = [s] ∧ Valid s := by
  match args with
  | [] => simp [result]
  | [s] => simp [result, malformed_iff]
  | _ :: _ :: _ => simp [result]

theorem result_iff (args : List String) (answer : Bool) :
    result args = some answer ↔
    ∃ s B, args = [s] ∧ parse s = some B ∧ GraphDecision.accepts B = answer := by
  match args with
  | [] => simp [result]
  | [s] => simp [result, classify, Option.map_eq_some_iff]
  | _ :: _ :: _ => simp [result]

end LVDecision

def main (args : List String) : IO UInt32 := do
  let r := LVDecision.result args
  match r with
  | none =>
    IO.eprintln (LVDecision.message r)
    return 2
  | some _ =>
    IO.println (LVDecision.message r)
    return 0
