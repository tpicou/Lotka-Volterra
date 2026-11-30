import Maths.SixSpeciesClassification.AveragedFamilyOrders
import Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF

namespace Maths.SixSpeciesClassification.AveragedFamilyClauses
open AveragedFamilyOrders Averaged4eInterpretation ProfileAUVWClauses ProfileAUVWMixtures
open BulkAveraged4e (Parameters Positive)
open ProfileAUVWInterpretation (Witness)

def cells := Averaged4eClauses.atlas.filter (fun r => r.guards.isEmpty)

inductive Check
  | common (r : Rule)
  | asymm (d : Bool) (i : Fin 6) (s t : Endpt)
  | between (d : Bool) (i : Fin 6) (s t u : Endpt)
  | trans (d : Bool) (i : Fin 6) (s t u : Endpt)
  | row (i : Fin 6) (s t : Mask) (on rev : Bool) (k : Fin 7)

def decodeCheck (n : Nat) : Check :=
  let arg (i : Nat) := ((n/32) / 128^i) % 128
  let point (i : Nat) : Endpt := if arg i < 64 then some (Fin.ofNat 64 (arg i)) else none
  let bit (i : Nat) := decide (arg i ≠ 0)
  let i := Fin.ofNat 6 (arg 1)
  match n % 32 with
  | 25 => .asymm (bit 0) i (point 2) (point 3)
  | 26 => .between (bit 0) i (point 2) (point 3) (point 4)
  | 27 => .trans (bit 0) i (point 2) (point 3) (point 4)
  | 28 => .row (Fin.ofNat 6 (arg 0)) (Fin.ofNat 64 (arg 1)) (Fin.ofNat 64 (arg 2))
      (bit 3) (bit 4) (Fin.ofNat 7 (arg 5))
  | _ => .common (ProfileAUVWCheckedCNF.ruleOfNat n)

def usable (q : Query) : Check → Bool
  | .common r => allowed q r && (match r with
    | .equation .. => false
    | .outsideRoot n => (Averaged4eClauses.atlas[n]?).any (fun row => row.guards.isEmpty)
    | _ => true)
  | _ => true

abbrev Literal := Nat × Bool

def literals (q : Query) : Check → List Literal
  | .common r => (Averaged4eClauses.input q r).map (fun l => (l.1.code,l.2))
  | .asymm d i s t => [(gtCode d i s t,false),(gtCode d i t s,false)]
  | .between d i s t u => [(gtCode d i s t,false),(gtCode d i s u,true),(gtCode d i u t,true)]
  | .trans d i s t u => [(gtCode d i s t,false),(gtCode d i t u,false),(gtCode d i s u,true)]
  | .row i s t on rev k => (9001+i.val,!on) :: (termCode i s t on rev k,false) ::
      List.ofFn (fun j : Fin 7 => (termCode i s t on (!rev) j,true))

def holds (v : Nat → Prop) (l : Literal) : Prop := if l.2 then v l.1 else ¬v l.1
def Valid (q : Query) (v : Nat → Prop) :=
  ¬v 8193 ∧ ∀ r, usable q r = true → ∃ l ∈ literals q r, holds v l

private theorem opposite {f : Fin 7 → ℝ} (z : ∑ j, f j = 0) (k : Fin 7) (h : 0 < f k) :
    ∃ j, f j < 0 := by
  by_contra! none
  exact (ne_of_gt (Finset.sum_pos' (fun j _ => none j) ⟨k,Finset.mem_univ _,h⟩)) z

theorem valid (q : Query) (o : Fin 8) (p : Parameters) (hp : Positive p) (hs : Signed o p)
    (w : Witness) (scenario : ScenarioFor cells q p w) : Valid q (truth o p w) := by
  classical
  refine ⟨truth_bottom o p w,?_⟩
  intro check ok
  cases check with
  | common r =>
    obtain ⟨permitted,specific⟩ := Bool.and_eq_true_iff.mp ok
    have h := law_for cells q p hp w scenario r permitted (by
      intro s t i dir tr eq
      subst r
      contradiction) (by
      intro n row eq found
      subst r
      exact List.mem_filter.mpr ⟨List.mem_of_getElem? found,by simpa [found] using specific⟩)
    obtain ⟨l,hl,hit⟩ := h
    refine ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    simpa [holds,model,truth_old] using hit
  | asymm d i s t =>
    simp [literals,holds,truth_gt o p hp w]
    grind
  | between d i s t u =>
    simp [literals,holds,truth_gt o p hp w]
    grind
  | trans d i s t u =>
    simp [literals,holds,truth_gt o p hp w]
    grind
  | row i s t on rev k =>
    simp only [literals,List.mem_cons,exists_eq_or_imp]
    by_cases eq : enabled o i = on
    · subst on
      right
      by_cases hit : truth o p w (termCode i s t (enabled o i) rev k)
      · right
        have sign := (term_spec o p hp hs w i s t rev k).mp hit
        have sum := row_zero p hp s t i
        have other : ∃ j, truth o p w (termCode i s t (enabled o i) (!rev) j) := by
          cases rev
          · obtain ⟨j,hj⟩ := opposite sum k sign
            exact ⟨j,(term_spec o p hp hs w i s t true j).mpr hj⟩
          · have sum' : (∑ j, -valueAt p s t i j) = 0 := by rw [Finset.sum_neg_distrib,sum,neg_zero]
            obtain ⟨j,hj⟩ := opposite sum' k (neg_pos.mpr sign)
            exact ⟨j,(term_spec o p hp hs w i s t false j).mpr (neg_lt_zero.mp hj)⟩
        obtain ⟨j,hj⟩ := other
        exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hj⟩
      · exact Or.inl hit
    · left
      cases on <;> simp_all [holds,truth_switch]

def code (l : Literal) : Int := if l.2 then (l.1 : Int) else -(l.1 : Int)
def checked (q : Query) (r : Check) (c : Sat.Clause) :=
  usable q r && (literals q r).all (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l))

def valuation (v : Nat → Prop) : Sat.Valuation := fun n => v (n+1)
def Sound (q : Query) (f : Sat.Fmla) := ∀ v, Valid q v → (valuation v).satisfies_fmla f

private theorem corresponds (v : Nat → Prop) (a : Literal) (s : Sat.Literal)
    (eq : dimacs s = code a) (hit : holds v a) : ¬(valuation v).neg s := by
  rcases a with ⟨n,b⟩
  cases s with
  | pos a =>
    cases b <;> simp [dimacs,code,holds] at eq hit
    · omega
    · change ¬¬v (a+1)
      exact not_not_intro ((show n = a+1 by omega) ▸ hit)
  | neg a =>
    cases b <;> simp [dimacs,code,holds] at eq hit
    · change ¬v (a+1)
      exact (show n = a+1 by omega) ▸ hit
    · omega

/-- A checked semantic clause can be weakened by the DIMACS input clause. -/
theorem satisfies_of_checked (v : Nat → Prop) (bottom : ¬v 8193) (ls : List Literal)
    (c : Sat.Clause) (subset : ls.all (fun l => l == (8193,true) || c.any (fun n => dimacs n == code l)) = true)
    (valid : ∃ l ∈ ls, holds v l) : (valuation v).satisfies_fmla (Sat.Fmla.one c) := by
  obtain ⟨l,hl,hit⟩ := valid
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp subset l hl) with bot | mem
  · have eq := eq_of_beq bot
    subst l
    exact False.elim (bottom hit)
  · obtain ⟨a,ha,eq⟩ := List.any_eq_true.mp mem
    have good := corresponds v l a (of_decide_eq_true eq) hit
    apply ProfileAProperGraphCommon.satisfy_one
    exact Averaged4eClauses.sat_of_member _ _ a ha good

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
elab "averaged_family_refutation " n:ident kind:term:max cnf:term:max trace:term:max
    origins:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let q ← Term.elabTermEnsuringType kind (mkConst ``Query)
    let q ← instantiateMVars q
    ProfileAUVWCheckedCNF.buildRefutation name cnf trace origins (mkApp (mkConst ``leaf) q)
      (mkApp (mkConst ``conjunction) q) (mkApp (mkConst ``Sound) q)
      (mkApp (mkConst ``refute) q) ``decodeCheck

end Maths.SixSpeciesClassification.AveragedFamilyClauses
