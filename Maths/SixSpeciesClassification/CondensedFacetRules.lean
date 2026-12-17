import Maths.SixSpeciesClassification.AveragedFamilyClauses
import Maths.SixSpeciesClassification.FamilyFacePlacement

/-! Interpretation of the proper-facet LRAT certificates in an arbitrary
normalized interaction matrix with the specified census masks. Every row
comparison is the difference of the same growth equation on two faces. -/
namespace Maths.SixSpeciesClassification.CondensedFacetRules

open FamilyFaceGeometry FamilyFaceOrders Averaged4eInterpretation ProfileAUVWClauses
open ProfileAUVWInterpretation (Witness)
open AveragedFamilyClauses (Check Literal holds code valuation satisfies_of_checked)

def pattern (arcs neg : Nat) (i j : Fin 6) : ProfileACanonical.ArcSign :=
  if i = j ∨ neg.testBit (6*j.val+i.val) then 2
  else if arcs.testBit (6*j.val+i.val) then 1 else 0

def usable : Check → Bool
  | .common (.outsideRoot _) | .common (.equation ..) => false
  | .common r => allowed .facet r
  | _ => true

def literals (arcs neg : Nat) : Check → List Literal
  | .row i s t _ rev k => (termCode (pattern arcs neg) i s t rev k, false) ::
      List.ofFn (fun j : Fin 7 => (termCode (pattern arcs neg) i s t (!rev) j, true))
  | r => AveragedFamilyClauses.literals .facet r

def Valid (arcs neg : Nat) (v : Nat → Prop) : Prop :=
  ¬ v 8193 ∧ ∀ r, usable r = true → ∃ l ∈ literals arcs neg r, holds v l

private theorem opposite {f : Fin 7 → ℝ} (zero : ∑ j, f j = 0) (k : Fin 7) (hit : 0 < f k) :
    ∃ j, f j < 0 := by
  by_contra! no
  exact (Finset.sum_pos' (fun j _ => no j) ⟨k,Finset.mem_univ _,hit⟩).ne' zero

theorem valid {P : Type} [Family P] (arcs neg : Nat) (p : P) (hp : Good p)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (pattern arcs neg i j) (matrix p i j))
    (w : Witness) (scenario : ScenarioFor [] .facet p w) :
    Valid arcs neg (truth (fun _ => false) p w) := by
  classical
  refine ⟨truth_bottom _ p w,?_⟩
  intro check ok
  cases check with
  | common r =>
    have allow : allowed .facet r = true := by cases r <;> simp_all [usable]
    obtain ⟨l,hl,hit⟩ := law_for [] .facet p hp w scenario r allow
      (by rintro s t i dir tr rfl; contradiction) (by rintro n row rfl; contradiction)
    exact ⟨_, List.mem_map.mpr ⟨l,hl,rfl⟩, by simpa [holds,model,truth_old] using hit⟩
  | asymm d i s t | between d i s t u | trans d i s t u =>
    simp [literals,AveragedFamilyClauses.literals,holds,truth_gt _ p hp w]
    grind
  | row i s t on rev k =>
    have spec := term_spec (pattern arcs neg)
      (by intro i j; unfold pattern; split <;> first | decide | split <;> decide)
      (fun _ => false) p hp signs w i s t
    simp only [literals,List.mem_cons,exists_eq_or_imp]
    by_cases hit : truth (fun _ => false) p w (termCode (pattern arcs neg) i s t rev k)
    · right
      have sign := (spec rev k).mp hit
      have sum := row_zero p hp s t i
      have witness : ∃ j, truth (fun _ => false) p w (termCode (pattern arcs neg) i s t (!rev) j) := by
        cases rev
        · obtain ⟨j,hj⟩ := opposite sum k sign
          exact ⟨j,(spec true j).mpr hj⟩
        · have z : (∑ j, -valueAt p s t i j) = 0 := by rw [Finset.sum_neg_distrib,sum,neg_zero]
          obtain ⟨j,hj⟩ := opposite z k (neg_pos.mpr sign)
          exact ⟨j,(spec false j).mpr (neg_lt_zero.mp hj)⟩
      obtain ⟨j,hj⟩ := witness
      exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
    · exact Or.inl hit

def checked (arcs neg : Nat) (r : Check) (c : Sat.Clause) :=
  usable r && (literals arcs neg r).all (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def Sound (arcs neg : Nat) (f : Sat.Fmla) :=
  ∀ v, Valid arcs neg v → (valuation v).satisfies_fmla f

theorem leaf (arcs neg : Nat) (r : Check) (c : Sat.Clause) (ok : checked arcs neg r c = true) :
    Sound arcs neg (Sat.Fmla.one c) := by
  intro v h
  obtain ⟨allowed,subset⟩ := Bool.and_eq_true_iff.mp ok
  exact satisfies_of_checked v h.1 _ c subset (h.2 r allowed)

theorem conjunction (arcs neg : Nat) (f g : Sat.Fmla) (a : Sound arcs neg f) (b : Sound arcs neg g) :
    Sound arcs neg (Sat.Fmla.and f g) :=
  fun v h => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v h) (b v h)

theorem refute (arcs neg : Nat) (f : Sat.Fmla) (proof : f.proof Sat.Clause.nil)
    (bound : Sound arcs neg f) (v : Nat → Prop) : ¬ Valid arcs neg v :=
  fun h => proof _ (bound v h)

open Lean Elab Command Meta in
elab "condensed_facet_refutation " n:ident arcs:num neg:num cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let specialize (c : Name) := mkApp2 (mkConst c) (mkNatLit arcs.getNat) (mkNatLit neg.getNat)
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (specialize ``leaf)
      (specialize ``conjunction) (specialize ``Sound) (specialize ``refute) ``AveragedFamilyClauses.decodeCheck

end Maths.SixSpeciesClassification.CondensedFacetRules
