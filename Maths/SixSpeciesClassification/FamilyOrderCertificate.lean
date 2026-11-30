import Maths.SixSpeciesClassification.FamilyFaceOrders
import Maths.SixSpeciesClassification.AveragedFamilyClauses

namespace Maths.SixSpeciesClassification.FamilyOrderCertificate
open FamilyFaceGeometry FamilyFaceOrders Averaged4eInterpretation
open ProfileAUVWClauses ProfileAUVWMixtures
open ProfileAUVWInterpretation (Witness mem_faces)
open AveragedFamilyClauses (Literal holds code valuation satisfies_of_checked)
variable {P : Type} [FamilyFaceGeometry.Family P]
noncomputable section


/-- Positive and weak growth requirements on one exact selection of occupied faces. -/
structure Row where
  members : List Mask
  rates : List (Mask × Fin 6 × Bool)

def Row.fits (R : Row) (p : P) (w : Witness) : Prop :=
  (∀ s, w.chosen s ↔ s ∈ R.members) ∧
  ∀ g ∈ R.rates, if g.2.2 then 0 < coordAt p g.1 g.2.1 else ¬0 < coordAt p g.1 g.2.1

def switches (o : Fin 64) (i : Fin 6) := o.val.testBit i.val

/-- The signed matrix at a row depends only on the switches named for that row. -/
structure Config where
  pattern : Fin 64 → Fin 6 → Fin 6 → ProfileACanonical.ArcSign
  rowBits : Fin 6 → List (Fin 6)
  row_binding : ∀ o b i, (∀ k ∈ rowBits i, switches o k = switches b k) →
    ∀ j, pattern b i j = pattern o i j
  atlas : List Row
  proper_rows : ∀ R ∈ atlas, ∀ s ∈ R.members, s.val < 63

variable (C : Config)

inductive Check
  | old (r : AveragedFamilyClauses.Check)
  | row (i : Fin 6) (s t : Mask) (bits : Fin 64) (rev : Bool) (k : Fin 7)
  | outside (idx : Nat)

def decodeCheck (n : Nat) : Check :=
  let arg (i : Nat) := ((n/32) / 128^i) % 128
  match n % 32 with
  | 28 => .row (Fin.ofNat 6 (arg 0)) (Fin.ofNat 64 (arg 1)) (Fin.ofNat 64 (arg 2))
      (Fin.ofNat 64 (arg 3)) (decide (arg 4 ≠ 0)) (Fin.ofNat 7 (arg 5))
  | 30 => .outside (arg 0)
  | _ => .old (AveragedFamilyClauses.decodeCheck n)

def usable (q : Query) : Check → Bool
  | .old (.common (.outsideRoot _)) | .old (.common (.equation ..)) | .old (.row ..) => false
  | .old (.common r) => allowed q r
  | .outside n => decide (q = .root) && (C.atlas[n]?).isSome
  | _ => true

def literals (q : Query) : Check → List Literal
  | .old c => AveragedFamilyClauses.literals q c
  | .outside n => match C.atlas[n]? with
    | none => []
    | some R => (faces.map (fun s => ((Atom.chosen s).code,decide (s ∉ R.members)))) ++
        (R.rates.map (fun g => ((flag g.1 g.2.1 true).code,!g.2.2)))
  | .row i s t b rev k =>
    ((C.rowBits i).map (fun j => (9001+j.val,!(switches b j)))) ++
    (termCode (C.pattern b) i s t rev k,false) ::
    List.ofFn (fun j : Fin 7 => (termCode (C.pattern b) i s t (!rev) j,true))

def Valid (q : Query) (v : Nat → Prop) :=
  ¬v 8193 ∧ ∀ r, usable C q r = true → ∃ l ∈ literals C q r, holds v l

private theorem opposite {f : Fin 7 → ℝ} (z : ∑ j, f j = 0) (k : Fin 7) (h : 0 < f k) :
    ∃ j, f j < 0 := by
  by_contra! none
  exact (ne_of_gt (Finset.sum_pos' (fun j _ => none j) ⟨k,Finset.mem_univ _,h⟩)) z

theorem valid (q : Query) (o : Fin 64) (p : P) (hp : Good p)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (C.pattern o i j) (matrix p i j))
    (w : Witness) (scenario : ScenarioFor [] q p w)
    (outside : q = .root → ∀ R ∈ C.atlas, ¬R.fits p w) : Valid C q (truth (switches o) p w) := by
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
        have deny := no _ (Or.inl ⟨s,mem_faces.mpr (C.proper_rows R mem s member),rfl⟩)
        exact deny (by simpa [holds,member,truth_old,interp] using absent)
    · intro g hg
      have deny := no _ (Or.inr ⟨g,hg,rfl⟩)
      cases hb : g.2.2 <;> simpa [hb,holds,truth_old,interp_flag p hp] using deny
  | row i s t b rev k =>
    by_cases same : ∀ j ∈ C.rowBits i, switches o j = switches b j
    · have bind := C.row_binding o b i same
      have eq (d : Bool) (k : Fin 7) : termCode (C.pattern b) i s t d k =
          termCode (C.pattern o) i s t d k := by simp only [termCode,bind]
      have spec := FamilyFaceOrders.term_spec (C.pattern o)
        (fun i j => (by decide : ∀ a : ProfileACanonical.ArcSign, a = 0 ∨ a = 1 ∨ a = 2) _)
        (switches o) p hp signs w i s t
      simp only [literals,List.mem_append,or_and_right,exists_or]
      right
      simp only [List.mem_cons,exists_eq_or_imp,eq]
      by_cases hit : truth (switches o) p w (termCode (C.pattern o) i s t rev k)
      · right
        have sign := (spec rev k).mp hit
        have sum := row_zero p hp s t i
        have other : ∃ j, truth (switches o) p w (termCode (C.pattern o) i s t (!rev) j) := by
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
  usable C q r && (literals C q r).all (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def Sound (q : Query) (f : Sat.Fmla) := ∀ v, Valid C q v → (valuation v).satisfies_fmla f

theorem leaf (q : Query) (r : Check) (c : Sat.Clause) (ok : checked C q r c = true) :
    Sound C q (Sat.Fmla.one c) := by
  intro v h
  obtain ⟨allowed,subset⟩ := Bool.and_eq_true_iff.mp ok
  exact satisfies_of_checked v h.1 _ c subset (h.2 r allowed)

theorem conjunction (q : Query) (f g : Sat.Fmla) (a : Sound C q f) (b : Sound C q g) :
    Sound C q (Sat.Fmla.and f g) :=
  fun v laws => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v laws) (b v laws)

theorem refute (q : Query) (f : Sat.Fmla) (proof : f.proof Sat.Clause.nil) (bound : Sound C q f)
    (v : Nat → Prop) : ¬Valid C q v := fun laws => proof _ (bound v laws)

open Lean Elab Command Meta in
elab "family_order_refutation " n:ident cfg:term:max kind:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let spec ← Term.elabTermEnsuringType cfg (mkConst ``Config)
    let q ← Term.elabTermEnsuringType kind (mkConst ``Query)
    let q ← instantiateMVars q
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (mkApp2 (mkConst ``leaf) spec q)
      (mkApp2 (mkConst ``conjunction) spec q) (mkApp2 (mkConst ``Sound) spec q)
      (mkApp2 (mkConst ``refute) spec q) ``decodeCheck

end

end Maths.SixSpeciesClassification.FamilyOrderCertificate
