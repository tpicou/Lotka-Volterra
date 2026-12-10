import Maths.SixSpeciesClassification.AdmissibleFlow
import Maths.SixSpeciesClassification.Relabeling
import Maths.SixSpeciesClassification.SchurNonpermanence

/-! The six-species classification as stated in the paper. The unrestricted
`Classification` is an open proposition. The theorems below prove restrictions
of it and the deletion property of its graph criterion. -/

namespace Maths.SixSpeciesClassification
open Maths.Counterexample
open Filter
open RelayChain.Obstructions (Pattern Admissible Embeds)

/-- Rows are recipients, columns are sources. -/
structure Seed where
  name : List Char
  rows : List (List Char)
  deriving DecidableEq

open Lean Elab Term in
elab "signedSeed% " name:str rows:str : term => do
  let entries := (rows.getString.splitOn "/").map String.toList
  return mkApp2 (mkConst ``Seed.mk) (toExpr name.getString.toList) (toExpr entries)

/- Read the three-column TSV and elaborate its recipient rows to literal lists.
The kernel can inspect these finite lists without running a compiled checker. -/
open Lean Elab Term in
elab "signedCatalogue% " file:term : term => do
  let .lit (.strVal raw) ← elabTerm file (some (mkConst ``String))
    | throwError "expected a catalogue string literal"
  let lines := ((raw.replace "\r" "").trimAscii.toString.splitOn "\n")
  unless lines.head? == some "name\tfamily\trecipient_rows" do
    throwError "unrecognized signed catalogue header"
  let entries ← lines.tail.mapM fun row => do
    let [name, _, signs] := row.splitOn "\t" | throwError "invalid catalogue row {row}"
    `(signedSeed% $(quote name) $(quote signs))
  elabTerm (← `([$entries.toArray,*])) (some (mkApp (mkConst ``List [.zero]) (mkConst ``Seed)))

/-- The same file supplies the catalogue printed in the paper. -/
def catalogue : List Seed := signedCatalogue%
  (include_str "../../research/six-species-classification/minimal-obstructions.tsv")
def Seed.entry (s : Seed) (i j : Nat) : Char := (s.rows[i]?.getD [])[j]?.getD '0'

private def valid (s : Seed) : Bool := Id.run do
  let n := s.rows.length
  return (n == 5 || n == 6) && s.rows.all (fun row =>
    row.length == n && row.all (fun c => c == '+' || c == '-' || c == '0')) &&
    (List.range n).all (fun i => s.entry i i == '-')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem catalogue_checked :
    catalogue.length = 49 ∧
    (catalogue.filter (fun s => s.rows.length == 5)).length = 4 ∧
    (catalogue.map Seed.name).Nodup ∧ (catalogue.map Seed.rows).Nodup ∧
    (∀ s ∈ catalogue, valid s = true) := by decide +kernel

abbrev Seed.graph (s : Seed) : Pattern where
  V := Fin s.rows.length
  finite := inferInstance
  matrix i j := if i = j then -1 else match s.entry i.val j.val with
    | '+' => 1
    | '-' => -1
    | _ => 0
  diagonal i := by simp

/-- Each nontrivial simple directed cycle contains exactly one negative edge.
An embedding preserves the sign of each specified off-diagonal edge. -/
def Criterion (H : Pattern) : Prop :=
  Admissible H ∧ ∀ s ∈ catalogue, ¬ Embeds s.graph H

/-- Exact sign agreement includes all zeros. This permits arbitrary magnitudes
and, unlike an embedding, cannot add an interaction. -/
def SameSigns (A B : Interaction) : Prop :=
  ∀ i j, (A i j < 0 ↔ B i j < 0) ∧ (0 < A i j ↔ 0 < B i j)

/-- The limiting inequalities used in the counterexample are exactly the
paper's common eventual box. The box is fixed before choosing the trajectory. -/
theorem permanent_iff_eventual_box (B : Interaction) (r : State) :
    Permanent B r ↔ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ ∀ x : ℝ → State,
      (∀ i, 0 < x 0 i) → Solution B r x → ∀ᶠ t in atTop, ∀ i, lo ≤ x t i ∧ x t i ≤ hi := by
  constructor
  · rintro ⟨d, hd, bounds⟩
    refine ⟨d/2, 1/d+d/2+1, by positivity, by have := one_div_pos.mpr hd; linarith, ?_⟩
    intro x hx sol
    apply eventually_all.mpr
    intro i
    filter_upwards [bounds x hx sol i (d/2) (half_pos hd)] with t ht
    constructor <;> linarith [ht.1, ht.2]
  · rintro ⟨lo, hi, hlo, hlt, bounds⟩
    have hhi := hlo.trans hlt
    let d := min lo (1/hi)
    have hd : 0 < d := lt_min hlo (one_div_pos.mpr hhi)
    have lower : d ≤ lo := min_le_left _ _
    have upper : hi ≤ 1/d := by
      calc hi = 1 / (1 / hi) := by simp
           _ ≤ 1/d := one_div_le_one_div_of_le hd (min_le_right _ _)
    refine ⟨d, hd, fun x hx sol i ε hε => ?_⟩
    filter_upwards [bounds x hx sol] with t ht
    constructor <;> linarith [(ht i).1, (ht i).2]

/-- The uniform bounds in the counterexample development apply to every global
forward solution. Here we also require such a solution from each positive start
for every realization to which the paper's equilibrium premise applies. -/
def EcologicalPermanence (A : Interaction) : Prop :=
  QualitativelyPermanent A ∧ ∀ (B : Interaction), SameSigns B A →
    ∀ r : State, (∃ z : State, (∀ i, 0 < z i) ∧ ∀ i, perCapita B r z i = 0) →
      ∀ z : State, (∀ i, 0 < z i) → ∃ x : ℝ → State, x 0 = z ∧ Solution B r x ∧
        ∀ t ≥ 0, ∀ i, 0 < x t i

theorem ecological_iff_of_admissible {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn)) : EcologicalPermanence A ↔ QualitativelyPermanent A := by
  refine ⟨And.left, fun h => ⟨h, fun B signs r _ => ?_⟩⟩
  have hb i := (signs i i).1.mpr (hn i)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  exact (admissible_global_bounds hb (RelayChain.Obstructions.admissible_of_embedding sub ha) r).1

/-- Open target for the full six-species theorem, including global existence. -/
def Classification : Prop :=
  ∀ (A : Interaction) (hn : ∀ i, A i i < 0),
    EcologicalPermanence A ↔ Criterion (graph A hn)
theorem embeds_trans {P H K : Pattern} (h : Embeds P H) (k : Embeds H K) : Embeds P K := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  exact ⟨f.trans g, fun i j hij =>
    ⟨(hg _ _ (f.injective.ne hij)).1 ∘ (hf i j hij).1,
     (hg _ _ (f.injective.ne hij)).2 ∘ (hf i j hij).2⟩⟩

theorem criterion_of_embedding {P H : Pattern} (sub : Embeds P H) (h : Criterion H) :
    Criterion P :=
  ⟨RelayChain.Obstructions.admissible_of_embedding sub h.1,
   fun s hs e => h.2 s hs (embeds_trans e sub)⟩

/-- The ecological edge-deletion corollary, with its outstanding premise explicit. -/
theorem edge_deletion_of_classification (hc : Classification) {A B : Interaction}
    (ha : ∀ i, A i i < 0) (hb : ∀ i, B i i < 0)
    (sub : ∀ i j, i ≠ j → (0 < B i j → 0 < A i j) ∧ (B i j < 0 → A i j < 0))
    (hp : EcologicalPermanence A) : EcologicalPermanence B :=
  (hc B hb).2 (criterion_of_embedding (H := graph A ha) ⟨Function.Embedding.refl _, sub⟩ ((hc A ha).1 hp))

private def incoming (s : Seed) : Bool :=
  (List.range s.rows.length).all fun i => (List.range s.rows.length).any fun j =>
    i != j && (s.entry i j == '+' || s.entry i j == '-')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem catalogue_incoming : ∀ s ∈ catalogue, incoming s = true := by decide +kernel

/-- Every graph whose off-diagonal arrows increase a rank satisfies the complete
equivalence with the actual catalogue, for arbitrary coefficients and rates. -/
theorem classification_of_rank {A : Interaction} {rank : Fin 6 → ℕ}
    (hn : ∀ i, A i i < 0) (hr : RankedSupport A rank) :
    EcologicalPermanence A ↔ Criterion (graph A hn) := by
  have hp := ranked_qualitatively_permanent hr hn
  refine ⟨fun _ => ⟨?_, ?_⟩, fun hc => (ecological_iff_of_admissible hn hc.1).2 hp⟩
  · intro I _ _ v p _ edges
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => rank (v i)) Finset.univ_nonempty
    exact False.elim ((hi _ (Finset.mem_univ (p i))).not_gt (hr _ _ (edges i).1 (edges i).2))
  · intro s hs he
    obtain ⟨f, hf⟩ := he
    have hvalid := catalogue_checked.2.2.2.2 s hs
    have dim : s.rows.length = 5 ∨ s.rows.length = 6 := by
      simpa [valid, Bool.and_eq_true, Bool.or_eq_true] using
        ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp hvalid).1)).1)
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin s.rows.length)) (fun i => rank (f i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hall := List.all_eq_true.mp (catalogue_incoming s hs)
    obtain ⟨j, hj, h⟩ := List.any_eq_true.mp (hall i.val (List.mem_range.mpr i.isLt))
    let k : Fin s.rows.length := ⟨j, List.mem_range.mp hj⟩
    have hij : i ≠ k := by
      have := (Bool.and_eq_true_iff.mp h).1
      exact fun e => (show i.val ≠ j by simpa using this) (congrArg Fin.val e)
    have sign := hf i k hij
    have hed : A (f i) (f k) ≠ 0 := by
      have hc : s.entry i.val k.val = '+' ∨ s.entry i.val k.val = '-' := by
        simpa [k] using (Bool.and_eq_true_iff.mp h).2
      rcases hc with hpos | hneg
      · exact ((sign.1 (by simp only [ite_eq_right hij, hpos]; norm_num)).ne')
      · exact ((sign.2 (by simp only [ite_eq_right hij, hneg]; norm_num)).ne)
    exact (hi _ (Finset.mem_univ k)).not_gt (hr _ _ (f.injective.ne hij.symm) hed)

private theorem transfer_failure {A B : Interaction} (hs : SameSigns A B)
    (hb : ¬ QualitativelyPermanent B) : ¬ QualitativelyPermanent A := by
  intro ha
  apply hb
  intro C hc
  exact ha C fun i j =>
    ⟨(hc i j).1.trans (hs i j).1.symm, (hc i j).2.trans (hs i j).2.symm⟩

private theorem classified_failure {A B : Interaction} (hn : ∀ i, A i i < 0)
    (hb : ∀ i, B i i < 0) (hs : SameSigns A B) (bad : ¬ QualitativelyPermanent B)
    (s : Seed) (listed : s ∈ catalogue) (copy : Embeds s.graph (graph B hb)) :
    ¬ QualitativelyPermanent A ∧ ¬ Criterion (graph A hn) := by
  have e : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(hs i j).2.mpr, (hs i j).1.mpr⟩⟩
  exact ⟨transfer_failure hs bad, fun h => h.2 s listed (embeds_trans copy e)⟩

private def w6 : Seed := signedSeed% "M1-out2-5-pos" "-++000/--0+00/-0-000/000--0/0000-+/0+000-"
private def t1 : Seed := signedSeed% "T1" "-00+00/0-00+0/00-00-/-00-0+/0-0--0/00+0+-"
private def t2 : Seed := signedSeed% "T2" "-00-00/0-00-0/00-00+/+00-0+/0+0--0/00-0+-"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem named_members : w6 ∈ catalogue ∧ t1 ∈ catalogue ∧ t2 ∈ catalogue := by
  decide +kernel

private theorem witness_diag (i : Fin 6) : realWitness i i < 0 := by
  change (witnessA i i : ℝ) < 0
  exact_mod_cast negative_diagonal i

def Seed.integerEntry (s : Seed) (i j : ℕ) : ℤ :=
  if i = j then -1 else match s.entry i j with
  | '+' => 1
  | '-' => -1
  | _ => 0

theorem matrix_eq_code (s : Seed) (i j : Fin s.rows.length) :
    s.graph.matrix i j = (s.integerEntry i.val j.val : ℝ) := by
  by_cases hij : i = j
  · subst j; simp [Seed.integerEntry]
  · simp only [Seed.integerEntry, ite_eq_right hij, ite_eq_right (Fin.val_ne_of_ne hij)]
    split <;> norm_num

private theorem w6_embedding : Embeds w6.graph (graph realWitness witness_diag) := by
  have agrees : ∀ i j : Fin 6, (0 < w6.integerEntry i j → 0 < witnessA i j) ∧
      (w6.integerEntry i j < 0 → witnessA i j < 0) := by decide +kernel
  refine ⟨Function.Embedding.refl _, fun i j _ => ?_⟩
  change (0 < w6.graph.matrix i j → 0 < (witnessA i j : ℝ)) ∧
    (w6.graph.matrix i j < 0 → (witnessA i j : ℝ) < 0)
  erw [matrix_eq_code w6 i j]
  exact_mod_cast agrees i j

open SchurCycle in
private theorem schur_diag (e : ℝ) (i : Fin 6) : (six e).A i i < 0 := by
  fin_cases i <;> norm_num [six]

open SchurCycle in
private theorem schur_code (e : ℤ) (i j : Fin 6) :
    ((six (e : ℚ)).A i j : ℝ) = (six (e : ℝ)).A i j := by
  fin_cases i <;> fin_cases j <;> norm_num [six]

open SchurCycle in
private theorem schur_embedding (s : Seed) (size : s.rows.length = 6) (e : ℤ)
    (agrees : ∀ i j : Fin 6, (0 < s.integerEntry i j → 0 < (six (e : ℚ)).A i j) ∧
      (s.integerEntry i j < 0 → (six (e : ℚ)).A i j < 0)) :
    Embeds s.graph (graph (six (e : ℝ)).A (schur_diag _)) := by
  let f : Fin s.rows.length ↪ Fin 6 := (finCongr size).toEmbedding
  refine ⟨f, fun i j _ => ?_⟩
  change (0 < s.graph.matrix i j → 0 < (six (e : ℝ)).A (f i) (f j)) ∧
    (s.graph.matrix i j < 0 → (six (e : ℝ)).A (f i) (f j) < 0)
  erw [matrix_eq_code s i j, ← schur_code e (f i) (f j)]
  have h := agrees (f i) (f j)
  change (0 < s.integerEntry i.val j.val → _) ∧ (s.integerEntry i.val j.val < 0 → _) at h
  exact_mod_cast h

open SchurCycle in
private theorem t1_embedding : Embeds t1.graph (graph (six 1).A (schur_diag 1)) := by
  simpa using schur_embedding t1 rfl 1 (by decide +kernel)

open SchurCycle in
private theorem t2_embedding : Embeds t2.graph (graph (six (-1)).A (schur_diag (-1))) := by
  simpa using schur_embedding t2 rfl (-1) (by decide +kernel)
/-- For all representatives of these three exact sign patterns, the published
criterion rejects the graph and the original ecological predicate fails. -/
theorem three_catalogued_failures {A : Interaction} (hn : ∀ i, A i i < 0)
    (hs : SameSigns A realWitness ∨ SameSigns A (SchurCycle.six 1).A ∨
      SameSigns A (SchurCycle.six (-1)).A) :
    ¬ QualitativelyPermanent A ∧ ¬ Criterion (graph A hn) := by
  rcases hs with hw | h₁ | h₂
  · have bad : ¬ QualitativelyPermanent realWitness := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := six_species_counterexample
      exact h
    exact classified_failure hn witness_diag hw bad w6 named_members.1 w6_embedding
  · exact classified_failure hn (schur_diag 1) h₁
      SchurNonpermanence.both_not_qualitatively_permanent.1 t1 named_members.2.1 t1_embedding
  · exact classified_failure hn (schur_diag (-1)) h₂
      SchurNonpermanence.both_not_qualitatively_permanent.2 t2 named_members.2.2 t2_embedding

/-- The three witness conclusions for every simultaneous relabeling and
every choice of magnitudes of the same exact sign pattern. -/
theorem three_failure_classes {A : Interaction} (hn : ∀ i, A i i < 0)
    (σ : Equiv.Perm (Fin 6))
    (hs : SameSigns (relabel σ A) realWitness ∨ SameSigns (relabel σ A) (SchurCycle.six 1).A ∨
      SameSigns (relabel σ A) (SchurCycle.six (-1)).A) :
    ¬ EcologicalPermanence A ∧ ¬ Criterion (graph A hn) := by
  have hdiag (i : Fin 6) : relabel σ A i i < 0 := hn (σ i)
  have sub : Embeds (graph (relabel σ A) hdiag) (graph A hn) :=
    ⟨σ.toEmbedding,fun _ _ _ => ⟨id,id⟩⟩
  obtain ⟨bad, rejected⟩ := three_catalogued_failures hdiag hs
  exact ⟨fun h => bad ((qualitative_relabel_iff σ A).2 h.1),
    fun h => rejected (criterion_of_embedding sub h)⟩

end Maths.SixSpeciesClassification
