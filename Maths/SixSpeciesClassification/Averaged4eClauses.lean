import Maths.SixSpeciesClassification.ProfileAUVWCheckedCNF
import Maths.SixSpeciesClassification.Averaged4eSignData

namespace Maths.SixSpeciesClassification.Averaged4eClauses
open ProfileAUVWClauses ProfileAUVWMixtures ProfileAUVWSignEquation
open Averaged4eSignData

structure CellRow where
  members : List Mask
  guards : List Slot
  deriving DecidableEq

/-- Exact occupied cells and nonpositive invasion guards, in certificate order. -/
def atlas : List CellRow := [
  ⟨[28,29,37,39,43,45,58],[]⟩,
  ⟨[28,29,37,39,43,45,58,60],[]⟩,
  ⟨[28,29,37,39,43,53,58],[]⟩,
  ⟨[28,29,37,39,43,53,58,60],[]⟩,
  ⟨[28,29,37,39,43,58],[]⟩,
  ⟨[28,29,37,39,43,58,60],[]⟩,
  ⟨[28,29,37,43,45,58],[]⟩,
  ⟨[28,29,37,43,45,58,60],[]⟩,
  ⟨[28,29,37,43,53,58],[]⟩,
  ⟨[28,29,37,43,53,58,60],[]⟩,
  ⟨[28,29,37,43,58],[]⟩,
  ⟨[28,29,37,43,58,60],[]⟩,
  ⟨[28,29,39,43,45,58],[]⟩,
  ⟨[28,29,39,43,45,58,60],[]⟩,
  ⟨[28,29,39,43,53,58],[]⟩,
  ⟨[28,29,39,43,53,58,60],[]⟩,
  ⟨[28,29,39,43,58],[]⟩,
  ⟨[28,29,39,43,58,60],[]⟩,
  ⟨[28,29,43,45,58],[]⟩,
  ⟨[28,29,43,45,58,60],[]⟩,
  ⟨[28,29,43,53,58],[]⟩,
  ⟨[28,29,43,53,58,60],[]⟩,
  ⟨[28,29,53,54],[(54,0),(53,3),(28,1)]⟩,
  ⟨[28,37,39,43,45,58],[]⟩,
  ⟨[28,37,39,43,45,58,60],[]⟩,
  ⟨[28,37,39,43,53,58],[]⟩,
  ⟨[28,37,39,43,53,58,60],[]⟩,
  ⟨[28,37,39,43,58],[]⟩,
  ⟨[28,37,39,43,58,60],[]⟩,
  ⟨[28,37,43,45,58],[]⟩,
  ⟨[28,37,43,45,58,60],[]⟩,
  ⟨[28,37,43,53,58],[]⟩,
  ⟨[28,37,43,53,58,60],[]⟩,
  ⟨[28,37,43,58],[]⟩,
  ⟨[28,37,43,58,60],[]⟩,
  ⟨[28,39,43,45,58],[]⟩,
  ⟨[28,39,43,45,58,60],[]⟩,
  ⟨[28,39,43,53,58],[]⟩,
  ⟨[28,39,43,53,58,60],[]⟩,
  ⟨[28,39,43,58],[]⟩,
  ⟨[28,39,43,58,60],[]⟩,
  ⟨[28,43,45,58],[]⟩,
  ⟨[28,43,45,58,60],[]⟩,
  ⟨[28,43,53,58],[]⟩,
  ⟨[28,43,53,58,60],[]⟩,
  ⟨[28,53,54],[(54,0),(53,3),(28,1)]⟩,
  ⟨[29,37,39,43,45,58],[]⟩,
  ⟨[29,37,39,43,45,58,60],[]⟩,
  ⟨[29,37,39,43,53,58],[]⟩,
  ⟨[29,37,39,43,53,58,60],[]⟩,
  ⟨[29,37,39,43,58],[]⟩,
  ⟨[29,37,39,43,58,60],[]⟩,
  ⟨[29,37,43,45,58],[]⟩,
  ⟨[29,37,43,45,58,60],[]⟩,
  ⟨[29,37,43,53,58],[]⟩,
  ⟨[29,37,43,53,58,60],[]⟩,
  ⟨[29,37,43,58],[]⟩,
  ⟨[29,37,43,58,60],[]⟩,
  ⟨[29,39,43,45,58],[]⟩,
  ⟨[29,39,43,45,58,60],[]⟩,
  ⟨[29,39,43,53,58],[]⟩,
  ⟨[29,39,43,53,58,60],[]⟩,
  ⟨[29,39,43,58],[]⟩,
  ⟨[29,39,43,58,60],[]⟩,
  ⟨[29,43,45,58],[]⟩,
  ⟨[29,43,45,58,60],[]⟩,
  ⟨[29,43,53,58],[]⟩,
  ⟨[29,43,53,58,60],[]⟩,
  ⟨[37,39,43,45,58,60],[]⟩,
  ⟨[37,39,43,53,58,60],[]⟩,
  ⟨[37,39,43,58,60],[]⟩,
  ⟨[37,43,45,58,60],[]⟩,
  ⟨[37,43,53,58,60],[]⟩,
  ⟨[37,43,58,60],[]⟩,
  ⟨[39,43,45,58,60],[]⟩,
  ⟨[39,43,53,58,60],[]⟩,
  ⟨[39,43,58,60],[]⟩,
  ⟨[43,45,58,60],[]⟩,
  ⟨[43,53,58,60],[]⟩,
  ⟨[53,54,60],[(54,0),(53,3),(60,1)]⟩]

def entries (s t : Mask) (i : Fin 6) : List (Term Slot) :=
  ⟨.neg,t,i⟩ :: List.ofFn (fun j => ⟨coeffSign t i (col s j),s,j⟩)

def exchangeClause (s t : Mask) (i : Fin 6) (forward : Bool) (trigger : Nat) : Clause :=
  let terms := entries s t i
  let oriented := if forward then terms else terms.map Term.reverse
  match (oriented.flatMap forcedOpposite).find? (fun f => (flag f.1.1 f.1.2 f.2).code == trigger) with
  | none => trivialClause
  | some l => neg (flag l.1.1 l.1.2 l.2) ::
      (oriented.flatMap possible).map (fun f => pos (flag f.1.1 f.1.2 f.2))

def outside (r : CellRow) : Clause :=
  faces.map (fun s => if s ∈ r.members then neg (.chosen s) else pos (.chosen s)) ++
  r.guards.map (fun g => pos (flag g.1 g.2 true))

/-- The common rules have the same definition in every sign class. Override
all profile-specific rules, including the special face-13 rule. -/
def input (q : Query) : Rule → Clause
  | .face13 | .equation _ (.diff _) _ _ => trivialClause
  | .equation s (.single t i) dir tr =>
    if resident t i then trivialClause else exchangeClause s t i dir tr
  | .outsideRoot idx => match atlas[idx]? with
    | some r => outside r | none => trivialClause
  | r => ProfileAUVWClauses.clause .u q r

def Valid (q : Query) (v : Atom → Prop) := ∀ r, allowed q r = true → satisfied v (input q r)

def checked (q : Query) (r : Rule) (c : Sat.Clause) :=
  allowed q r && (input q r).all (fun l => c.any (fun n => dimacs n == literalCode l))

def Sound (q : Query) (f : Sat.Fmla) : Prop :=
  ∀ v, Valid q v → (valuation v).satisfies_fmla f
theorem sat_of_member (v : Sat.Valuation) (c : List Sat.Literal) (a : Sat.Literal)
    (ha : a ∈ c) (ht : ¬v.neg a) : v.satisfies c := by
  induction c with
  | nil => contradiction
  | cons b bs ih =>
    intro hn
    rcases List.mem_cons.mp ha with rfl | hb
    · exact False.elim (ht hn)
    · exact ih hb

theorem leaf (q : Query) (rule : Rule) (c : Sat.Clause)
    (test : checked q rule c = true) : Sound q (Sat.Fmla.one c) := by
  intro v laws
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨l,hl,good⟩ := laws rule ok
  obtain ⟨a,ha,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp all l hl)
  have trueLit := correspondence v l a (of_decide_eq_true eq) good
  apply ProfileAProperGraphCommon.satisfy_one
  exact sat_of_member _ _ a ha trueLit

theorem conjunction (q : Query) (f g : Sat.Fmla)
    (a : Sound q f) (b : Sound q g) : Sound q (Sat.Fmla.and f g) :=
  fun v laws => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v laws) (b v laws)

theorem refute (q : Query) (f : Sat.Fmla)
    (unsat : f.proof Sat.Clause.nil) (bound : Sound q f) (v : Atom → Prop) : ¬Valid q v :=
  fun laws => unsat _ (bound v laws)


end Maths.SixSpeciesClassification.Averaged4eClauses
