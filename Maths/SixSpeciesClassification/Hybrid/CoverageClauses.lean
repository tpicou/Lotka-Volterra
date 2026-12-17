import Maths.SixSpeciesClassification.Hybrid.Coverage

/-! An interval covers supports b between two masks. A lower mask can
already violate the graph criterion, an upper mask can miss a cut or be
covered by a deletion-safe template, and a point can use an exact proof.
The graph criterion is downward closed. None of these reductions assumes
that qualitative permanence is downward closed. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage

abbrev Interval := ℕ × ℕ
abbrev Rows := Array Interval

def Fits (r : Interval) (b : Bits) : Prop :=
  Below (bits r.1) b ∧ Below b (bits r.2)

def ValidRow (r : Interval) : Prop :=
  ∀ b, Candidate b → Fits r b → Maths.LotkaVolterra.QualitativelyPermanent (matrix b)

theorem below_antisymm {a b : Bits} (h : Below a b) (g : Below b a) : a = b := by
  funext k
  cases ha : a k <;> cases hb : b k
  · rfl
  · exact (Bool.false_ne_true (ha.symm.trans (g k hb))).elim
  · exact (Bool.false_ne_true (hb.symm.trans (h k ha))).elim
  · rfl

theorem connected_mono {a b : Bits} (h : Below a b) (ha : Connected a) : Connected b := by
  intro S ne proper
  obtain ⟨i,hi,j,hj,hit⟩ := ha S ne proper
  exact ⟨i,hi,j,hj,h _ hit⟩

/-- A smaller support in these coordinates embeds without a change of signs. -/
theorem graph_mono {a b : Bits} (h : Below a b) :
    RelayChain.Obstructions.Embeds (graph (matrix a) (diagonal a))
      (graph (matrix b) (diagonal b)) := by
  refine ⟨Function.Embedding.refl _,?_⟩
  change ∀ i j : Vertex, i ≠ j →
    (0 < matrix a i j → 0 < matrix b i j) ∧ (matrix a i j < 0 → matrix b i j < 0)
  intro i j ne
  by_cases hit : a (slot j i) = true
  · simp [matrix,input,hit,h _ hit]
  · simp [matrix,input,ne,hit]

theorem accept_smaller {a b : Bits} (h : Below a b)
    (ok : GraphDecision.accepts (input b) = true) :
    GraphDecision.accepts (input a) = true :=
  (accepts_iff a).mpr (criterion_of_embedding (graph_mono h) ((accepts_iff b).mp ok))

theorem valid_rejected {lo hi : ℕ} (bad : GraphDecision.accepts (input (bits lo)) = false) :
    ValidRow (lo,hi) := by
  intro b hb h
  exact (Bool.false_ne_true (bad.symm.trans (accept_smaller h.1 hb.2.2))).elim

/-- A direct rejection witness can avoid running the full catalogue test. -/
theorem valid_forbidden {lo hi : ℕ}
    (bad : ¬ Criterion (graph (matrix (bits lo)) (diagonal (bits lo)))) :
    ValidRow (lo,hi) := by
  intro b hb h
  exact (bad (criterion_of_embedding (graph_mono h.1) ((accepts_iff b).mp hb.2.2))).elim

theorem valid_cut {lo hi : ℕ} (S : Finset Vertex) (ne : S.Nonempty) (proper : S ≠ Finset.univ)
    (cut : ∀ i ∈ S, ∀ j ∉ S, bits hi (slot j i) = false) :
    ValidRow (lo,hi) := by
  intro b hb h
  obtain ⟨i,inside,j,outside,hit⟩ := connected_mono h.2 hb.1 S ne proper
  exact (Bool.false_ne_true ((cut i inside j outside).symm.trans hit)).elim

theorem valid_template {lo hi : ℕ} (good : Solved (bits hi)) : ValidRow (lo,hi) :=
  fun b hb h => good b hb h.2

theorem valid_point {n : ℕ} (good : Maths.LotkaVolterra.QualitativelyPermanent (matrix (bits n))) :
    ValidRow (n,n) := by
  intro b _ h
  exact (below_antisymm h.1 h.2) ▸ good

def row (rows : Rows) (i : ℕ) : Interval := rows[i]?.getD (0,0)

/-- All supports must hit a supplied row, even those rejected by graph tests. -/
def Exhaustive (rows : Rows) : Prop :=
  ∀ b : Bits, ∃ i : ℕ, i < rows.size ∧ Fits (row rows i) b

theorem strong_of_rows (rows : Rows) (cover : Exhaustive rows)
    (valid : ∀ i, i < rows.size → ValidRow (row rows i)) : StrongSuffices := by
  intro b hb
  obtain ⟨i,hi,h⟩ := cover b
  exact valid i hi b hb h

theorem criterion_of_rows (cuts : ReducibleSuffices) (rows : Rows) (cover : Exhaustive rows)
    (valid : ∀ i, i < rows.size → ValidRow (row rows i)) : CriterionSuffices :=
  suffices_iff.mpr ⟨cuts,strong_of_rows rows cover valid⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``valid_rejected,``valid_forbidden,``valid_cut,``valid_template,``valid_point,
      ``strong_of_rows,``criterion_of_rows] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage
