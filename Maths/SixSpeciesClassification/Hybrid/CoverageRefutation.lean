import Maths.SixSpeciesClassification.Hybrid.CoverageClauses
import Maths.SixSpeciesClassification.AveragedFamilyClauses

/-! LRAT bridge for the complement of a union of support intervals.
DIMACS variable k+1 represents slot k. A required edge contributes a
negative literal. An excluded edge contributes a positive literal.
Every clause is checked against the indexed interval before replay. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Refutation
open AveragedFamilyClauses (Literal holds code valuation satisfies_of_checked)
open ProfileAUVWClauses (dimacs)

def literals (r : Interval) : List Literal :=
  (((List.finRange 30).filter (bits r.1)).map fun k => (k.val+1,false)) ++
    (((List.finRange 30).filter fun k => !(bits r.2 k)).map fun k => (k.val+1,true))

def truth (b : Bits) (n : ℕ) : Prop := ∃ k : Slot, k.val+1 = n ∧ b k = true

theorem truth_at (b : Bits) (k : Slot) : truth b (k.val+1) ↔ b k = true := by
  constructor
  · rintro ⟨j,eq,hit⟩
    have same : j = k := Fin.ext (Nat.succ.inj eq)
    exact same ▸ hit
  · exact fun h => ⟨k,rfl,h⟩

theorem hit (r : Interval) (b : Bits) (miss : ¬ Fits r b) :
    ∃ l ∈ literals r, holds (truth b) l := by
  by_cases low : Below (bits r.1) b
  · have high : ¬ Below b (bits r.2) := fun h => miss ⟨low,h⟩
    unfold Below at high
    obtain ⟨k,hk⟩ := not_forall.mp high
    obtain ⟨yes,no⟩ := not_imp.mp hk
    refine ⟨(k.val+1,true),List.mem_append.mpr (Or.inr ?_),?_⟩
    · exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [no]⟩,rfl⟩
    · exact (truth_at b k).mpr yes
  · unfold Below at low
    obtain ⟨k,hk⟩ := not_forall.mp low
    obtain ⟨yes,no⟩ := not_imp.mp hk
    refine ⟨(k.val+1,false),List.mem_append.mpr (Or.inl ?_),?_⟩
    · exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,yes⟩,rfl⟩
    · exact mt (truth_at b k).mp no

def checked (rows : Rows) (i : ℕ) (c : Sat.Clause) : Bool :=
  decide (i < rows.size) &&
    (literals (row rows i)).all (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def Sound (rows : Rows) (f : Sat.Fmla) : Prop :=
  ∀ b : Bits, (∀ i, i < rows.size → ¬ Fits (row rows i) b) →
    (valuation (truth b)).satisfies_fmla f

theorem leaf (rows : Rows) (i : ℕ) (c : Sat.Clause) (ok : checked rows i c = true) :
    Sound rows (.one c) := by
  intro b miss
  obtain ⟨bound,subset⟩ := Bool.and_eq_true_iff.mp ok
  have bottom : ¬ truth b 8193 := by
    rintro ⟨k,h,_⟩
    omega
  exact satisfies_of_checked _ bottom _ c subset
    (hit (row rows i) b (miss i (of_decide_eq_true bound)))

theorem conjunction (rows : Rows) (f g : Sat.Fmla) (a : Sound rows f) (b : Sound rows g) :
    Sound rows (.and f g) :=
  fun v h => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v h) (b v h)

theorem refute (rows : Rows) (f : Sat.Fmla) (proof : f.proof Sat.Clause.nil)
    (bound : Sound rows f) : Exhaustive rows := by
  intro b
  by_contra miss
  exact proof _ (bound b (fun i hi fit => miss ⟨i,hi,fit⟩))

def indexOfNat (n : ℕ) : ℕ := n

open Lean Elab Command Meta in
elab "coverage_refutation " n:ident rows:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let rs ← Term.elabTermEnsuringType rows (mkConst ``Rows)
    let rs ← instantiateMVars rs
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (mkApp (mkConst ``leaf) rs)
      (mkApp (mkConst ``conjunction) rs) (mkApp (mkConst ``Sound) rs)
      (mkApp (mkConst ``refute) rs) ``indexOfNat

open Lean Elab Command in
run_cmd do
  for decl in #[``hit,``leaf,``conjunction,``refute] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Refutation
