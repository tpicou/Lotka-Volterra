import Maths.SixSpeciesClassification.DistinctGeometry
import Maths.SixSpeciesClassification.AveragedFamilyClauses

namespace Maths.SixSpeciesClassification.DistinctClauses
open DistinctRealization FamilyFaceGeometry FamilyFaceOrders Averaged4eInterpretation
open ProfileAUVWClauses ProfileAUVWMixtures
open ProfileAUVWInterpretation (Witness mem_faces)
open AveragedFamilyClauses (Literal holds code valuation satisfies_of_checked)
open BulkDistinct (Parameters Positives)
noncomputable section

structure Row where
  members : List Mask
  gains : List (Mask × Fin 6)

def ordinary : List Row :=
  [⟨[26,28,37,44,50],[(26,5),(28,0),(50,2)]⟩,
   ⟨[26,28,37,44,51],[(26,5),(28,0),(51,2)]⟩,
   ⟨[26,28,37,44,50,51],[(26,5),(28,0),(50,2)]⟩]

def residuals : List (List Mask) := [
  [26,27,28,29,37,44,50],
  [26,27,28,29,37,44,50,51],
  [26,27,28,29,37,44,50,51,54],
  [26,27,28,29,37,44,50,54],
  [26,27,28,29,37,44,51],
  [26,27,28,29,37,44,51,54],
  [26,27,28,29,37,44,51,58],
  [26,27,28,29,37,50],
  [26,27,28,29,37,50,54],
  [26,27,28,37,44,50],
  [26,27,28,37,44,50,51],
  [26,27,28,37,44,50,51,54],
  [26,27,28,37,44,50,54],
  [26,27,28,37,44,51],
  [26,27,28,37,44,51,54],
  [26,27,28,37,44,51,58],
  [26,27,28,37,50],
  [26,27,28,37,50,54],
  [26,28,29,37,44,50],
  [26,28,29,37,44,50,51],
  [26,28,29,37,44,50,51,54],
  [26,28,29,37,44,50,54],
  [26,28,29,37,44,51],
  [26,28,29,37,44,51,54],
  [26,28,29,37,44,51,58],
  [26,28,29,37,50],
  [26,28,29,37,50,54],
  [26,28,37,44,50,51,54],
  [26,28,37,44,50,54],
  [26,28,37,44,51,54],
  [26,28,37,44,51,58],
  [26,28,37,50],
  [26,28,37,50,54],
  [27,28,29,37,44,50],
  [27,28,29,37,44,50,51],
  [27,28,29,37,44,50,51,54],
  [27,28,29,37,44,50,54],
  [27,28,29,37,44,51],
  [27,28,29,37,44,51,54],
  [27,28,29,37,44,51,58],
  [27,28,29,37,50],
  [27,28,29,37,50,54],
  [27,28,37,44,50],
  [27,28,37,44,50,51],
  [27,28,37,44,50,51,54],
  [27,28,37,44,50,54],
  [27,28,37,44,51],
  [27,28,37,44,51,54],
  [27,28,37,44,51,58],
  [27,28,37,50],
  [27,28,37,50,54]]

/-- Off-support gains at the faces which can be discarded, and the source gains. -/
def gainsFor (members : List Mask) : List (Mask × Fin 6) :=
  (26,5) :: ([(29,1),(29,5),(50,2),(51,2),(54,0),(54,3),(58,0),(58,2)] :
    List (Mask × Fin 6)).filter (fun g => decide (g.1 ∈ members))

def atlas := ordinary ++ residuals.map (fun members => ⟨members,gainsFor members⟩)

def fits (p : Parameters) (w : Witness) (R : Row) : Prop :=
  (∀ s, w.chosen s ↔ s ∈ R.members) ∧ ∀ g ∈ R.gains, 0 < coordAt p g.1 g.2

def switches (o : Fin 16) (i : Fin 6) := o.val.testBit i.val

def rowBits (i : Fin 6) : List (Fin 6) :=
  if i = 0 then [1,2] else if i = 2 then [0] else if i = 5 then [3] else []

theorem row_binding : ∀ (o b : Fin 16) (i : Fin 6),
    (∀ k ∈ rowBits i, switches o k = switches b k) → ∀ j, variant b i j = variant o i j := by decide

inductive Check
  | old (r : AveragedFamilyClauses.Check)
  | row (i : Fin 6) (s t : Mask) (bits : Fin 16) (rev : Bool) (k : Fin 7)
  | outside (idx : Nat)

def decodeCheck (n : Nat) : Check :=
  let arg (i : Nat) := ((n/32) / 128^i) % 128
  match n % 32 with
  | 28 => .row (Fin.ofNat 6 (arg 0)) (Fin.ofNat 64 (arg 1)) (Fin.ofNat 64 (arg 2))
      (Fin.ofNat 16 (arg 3)) (decide (arg 4 ≠ 0)) (Fin.ofNat 7 (arg 5))
  | 30 => .outside (arg 0)
  | _ => .old (AveragedFamilyClauses.decodeCheck n)

def usable (q : Query) : Check → Bool
  | .old (.common (.outsideRoot _)) | .old (.common (.equation ..)) | .old (.row ..) => false
  | .old (.common r) => allowed q r
  | .outside n => decide (q = .root) && (atlas[n]?).isSome
  | _ => true

def literals (q : Query) : Check → List Literal
  | .old c => AveragedFamilyClauses.literals q c
  | .outside n => match atlas[n]? with
    | none => []
    | some R => (faces.map (fun s => ((Atom.chosen s).code,decide (s ∉ R.members)))) ++
        (R.gains.map (fun g => ((flag g.1 g.2 true).code,false)))
  | .row i s t b rev k =>
    ((rowBits i).map (fun j => (9001+j.val,!(switches b j)))) ++
    (termCode (variant b) i s t rev k,false) ::
    List.ofFn (fun j : Fin 7 => (termCode (variant b) i s t (!rev) j,true))

def Valid (q : Query) (v : Nat → Prop) :=
  ¬v 8193 ∧ ∀ r, usable q r = true → ∃ l ∈ literals q r, holds v l

set_option maxRecDepth 10000 in
theorem proper_rows : ∀ R ∈ atlas, ∀ s ∈ R.members, s.val < 63 := by decide

private theorem opposite {f : Fin 7 → ℝ} (z : ∑ j, f j = 0) (k : Fin 7) (h : 0 < f k) :
    ∃ j, f j < 0 := by
  by_contra! none
  exact (ne_of_gt (Finset.sum_pos' (fun j _ => none j) ⟨k,Finset.mem_univ _,h⟩)) z

theorem valid (q : Query) (o : Fin 16) (p : Parameters) (hp : Positives p)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (variant o i j) (BulkDistinct.matrix p i j))
    (w : Witness) (scenario : ScenarioFor [] q p w)
    (outside : q = .root → ∀ R ∈ atlas, ¬fits p w R) : Valid q (truth (switches o) p w) := by
  classical
  refine ⟨truth_bottom _ p w,?_⟩
  intro check ok
  cases check with
  | old c =>
    cases c with
    | common r =>
      have allow : allowed q r = true := by cases r <;> simp_all [usable]
      have law := law_for [] q p hp w scenario r allow
        (by rintro s t i dir tr rfl; contradiction)
        (by rintro n row rfl; contradiction)
      obtain ⟨l,hl,hit⟩ := law
      refine ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
      simpa [holds,model,truth_old] using hit
    | asymm d i s t | between d i s t u | trans d i s t u =>
      simp [literals,AveragedFamilyClauses.literals,holds,truth_gt _ p hp w]
      grind
    | row _ _ _ _ _ _ => contradiction
  | outside n =>
    obtain ⟨root,found⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨R,hn⟩ := Option.isSome_iff_exists.mp found
    have mem := List.mem_of_getElem? hn
    have fail := outside (of_decide_eq_true root) R mem
    by_contra! no
    apply fail
    simp only [literals,hn,List.mem_append,List.mem_map] at no
    constructor
    · intro s
      constructor
      · intro selected
        by_contra absent
        have deny := no _ (Or.inl ⟨s,mem_faces.mpr (scenario.chosenBound s selected),rfl⟩)
        exact deny (by simpa [holds,absent,truth_old,interp] using selected)
      · intro member
        by_contra absent
        have deny := no _ (Or.inl ⟨s,mem_faces.mpr (proper_rows R mem s member),rfl⟩)
        exact deny (by simpa [holds,member,truth_old,interp] using absent)
    · intro g hg
      by_contra neg
      have deny := no _ (Or.inr ⟨g,hg,rfl⟩)
      exact deny (by simpa [holds,truth_old,interp_flag p hp] using neg)
  | row i s t b rev k =>
    by_cases same : ∀ j ∈ rowBits i, switches o j = switches b j
    · have bind := row_binding o b i same
      have eq (d : Bool) (k : Fin 7) : termCode (variant b) i s t d k =
          termCode (variant o) i s t d k := by simp only [termCode,bind]
      have spec := FamilyFaceOrders.term_spec (variant o)
        ((by decide : ∀ a i j, variant a i j = 0 ∨ variant a i j = 1 ∨ variant a i j = 2) o)
        (switches o) p hp signs w i s t
      simp only [literals,List.mem_append,or_and_right,exists_or]
      right
      simp only [List.mem_cons,exists_eq_or_imp,eq]
      by_cases hit : truth (switches o) p w (termCode (variant o) i s t rev k)
      · right
        have sign := (spec rev k).mp hit
        have sum := row_zero p hp s t i
        have other : ∃ j, truth (switches o) p w (termCode (variant o) i s t (!rev) j) := by
          cases rev
          · obtain ⟨j,hj⟩ := opposite sum k sign
            exact ⟨j,(spec true j).mpr hj⟩
          · have sum' : (∑ j, -valueAt p s t i j) = 0 := by rw [Finset.sum_neg_distrib,sum,neg_zero]
            obtain ⟨j,hj⟩ := opposite sum' k (neg_pos.mpr sign)
            exact ⟨j,(spec false j).mpr (neg_lt_zero.mp hj)⟩
        obtain ⟨j,hj⟩ := other
        exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
      · exact Or.inl hit
    · push Not at same
      obtain ⟨j,hj,diff⟩ := same
      refine ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨j,hj,rfl⟩),?_⟩
      cases hs : switches b j <;> simp_all [holds,truth_switch]

def checked (q : Query) (r : Check) (c : Sat.Clause) :=
  usable q r && (literals q r).all (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def Sound (q : Query) (f : Sat.Fmla) := ∀ v, Valid q v → (valuation v).satisfies_fmla f

theorem leaf (q : Query) (r : Check) (c : Sat.Clause) (ok : checked q r c = true) :
    Sound q (Sat.Fmla.one c) := by
  intro v h
  obtain ⟨allowed,subset⟩ := Bool.and_eq_true_iff.mp ok
  exact satisfies_of_checked v h.1 _ c subset (h.2 r allowed)

theorem conjunction (q : Query) (f g : Sat.Fmla) (a : Sound q f) (b : Sound q g) :
    Sound q (Sat.Fmla.and f g) :=
  fun v laws => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v laws) (b v laws)

theorem refute (q : Query) (f : Sat.Fmla) (proof : f.proof Sat.Clause.nil) (bound : Sound q f)
    (v : Nat → Prop) : ¬Valid q v := fun laws => proof _ (bound v laws)

open Lean Elab Command Meta in
elab "distinct_family_refutation " n:ident kind:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let q ← Term.elabTermEnsuringType kind (mkConst ``Query)
    let q ← instantiateMVars q
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (mkApp (mkConst ``leaf) q)
      (mkApp (mkConst ``conjunction) q) (mkApp (mkConst ``Sound) q)
      (mkApp (mkConst ``refute) q) ``decodeCheck

end

end Maths.SixSpeciesClassification.DistinctClauses
