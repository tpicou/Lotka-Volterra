import Maths.SixSpeciesClassification.ProfileAUVWGeometry
import Maths.SixSpeciesClassification.ProfileAUVWSignData
import Maths.SixSpeciesClassification.ProfileAUVWAtlas

/-! Finite clauses for the proper-facet, proper-subface and atlas tests. The
encoding uses one-based DIMACS variable numbers. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWClauses
open ProfileAUVWRealization ProfileAUVWGeometry ProfileAUVWMixtures ProfileAUVWPolynomial
open ProfileAUVWSignEquation ProfileAUVWSignedBasis ProfileAUVWRootChecks

inductive Query | facet | subfaces | root deriving DecidableEq

inductive Atom
  | rate (s : Mask) (i : Fin 6) (pos : Bool)
  | physical (s : Mask)
  | active (s : Mask)
  | chosen (s : Mask)
  | edge (s t : Mask)
  | loss (s : Mask) (i : Fin 6)
  | bad (s : Mask) (i : Fin 6)
  | weak35
  | row (i : Fin 6)
  | outer (s : Mask)
  deriving DecidableEq

def Atom.code : Atom → Nat
  | .rate s i pos => 1 + 6*s.val+i.val + (if pos then 0 else 384)
  | .physical s => 769+s.val
  | .active s => 833+s.val
  | .chosen s => 897+s.val
  | .edge s t => 961+64*s.val+t.val
  | .loss s i => 6001+6*s.val+i.val
  | .bad s i => 7001+6*s.val+i.val
  | .weak35 => 7999
  | .row i => 8001+i.val
  | .outer s => 8101+s.val

def decode (n : Nat) : Atom :=
  if n < 769 then .rate (Fin.ofNat 64 ((n-1)%384/6)) (Fin.ofNat 6 (n-1)) (decide (n ≤ 384))
  else if n < 833 then .physical (Fin.ofNat 64 (n-769))
  else if n < 897 then .active (Fin.ofNat 64 (n-833))
  else if n < 961 then .chosen (Fin.ofNat 64 (n-897))
  else if n < 6001 then .edge (Fin.ofNat 64 ((n-961)/64)) (Fin.ofNat 64 (n-961))
  else if n < 7001 then .loss (Fin.ofNat 64 ((n-6001)/6)) (Fin.ofNat 6 (n-6001))
  else if n < 7999 then .bad (Fin.ofNat 64 ((n-7001)/6)) (Fin.ofNat 6 (n-7001))
  else if n < 8001 then .weak35
  else if n < 8101 then .row (Fin.ofNat 6 (n-8001))
  else .outer (Fin.ofNat 64 (n-8101))

set_option maxRecDepth 10000 in
theorem decode_code (a : Atom) : decode a.code = a := by cases a <;> decide +revert

abbrev Lit := Atom × Bool
abbrev Clause := List Lit
def pos (a : Atom) : Lit := (a,true)
def neg (a : Atom) : Lit := (a,false)
def flag (s : Mask) (i : Fin 6) (d : Bool) : Atom := .rate (erase s i) i d
def species : List (Fin 6) := List.finRange 6
def faces : List Mask := (List.finRange 64).filter (fun s => decide (s.val < 63))

def col (s : Mask) (j : Fin 6) : Fin 12 :=
  ⟨column s j,by dsimp [column]; split <;> omega⟩

inductive Row
  | single (t : Mask) (i : Fin 6)
  | diff (p : Fin 6)
  deriving DecidableEq

def Row.entries (k : Relative) (s : Mask) : Row → List (Term Slot)
  | .single t i =>
    ⟨.neg,t,i⟩ :: List.ofFn (fun j => ⟨ProfileAUVWSignTable.coeffSign k t i (col s j),s,j⟩)
  | .diff h =>
    let (a,b,i) := ProfileAUVWSignTable.comparison h
    ⟨.neg,a,i⟩ :: ⟨.pos,b,i⟩ :: List.ofFn (fun j => ⟨ProfileAUVWSignTable.diffSign k h (col s j),s,j⟩)

def Row.usable : Row → Bool
  | .single t i => !resident t i
  | .diff _ => true


def literalCode (l : Lit) : Int := if l.2 then (l.1.code : Int) else -(l.1.code : Int)
def model (v : Atom → Prop) (l : Lit) : Prop := if l.2 then v l.1 else ¬v l.1
def satisfied (v : Atom → Prop) (c : Clause) : Prop := ∃ l ∈ c, model v l

def trivialClause : Clause := [pos .weak35,neg .weak35]

def rowClause (k : Relative) (s : Mask) (row : Row) (forward : Bool) (trigger : Nat) : Clause :=
  let terms := row.entries k s
  let oriented := if forward then terms else terms.map Term.reverse
  let required := oriented.flatMap forcedOpposite
  match required.find? (fun f => (flag f.1.1 f.1.2 f.2).code == trigger) with
  | none => trivialClause
  | some l => neg (flag l.1.1 l.1.2 l.2) ::
      (oriented.flatMap possible).map (fun f => pos (flag f.1.1 f.1.2 f.2))

inductive Rule
  | sign (s : Mask) (i : Fin 6)
  | physicalPos (s : Mask) (i : Fin 6)
  | physicalIff (s : Mask)
  | full
  | face13
  | invader (s t : Mask)
  | equation (s : Mask) (row : Row) (forward : Bool) (trigger : Nat)
  | activeNonempty
  | activePhysical (s : Mask)
  | next (s : Mask) (outgoing : Bool)
  | endpoint (s t : Mask) (source : Bool)
  | edgeSign (s t : Mask) (i : Fin 6) (gain : Bool)
  | choose
  | chosenValid (s : Mask)
  | lossWitness (s : Mask) (i : Fin 6) (membership : Bool)
  | compensation (s : Mask) (i : Fin 6)
  | omit
  | facet (i : Fin 6) (s : Mask)
  | outerChoice
  | outerPhysical (t : Mask)
  | outerRow (t : Mask) (i : Fin 6)
  | outside (t s : Mask)
  | badGain (s : Mask) (i : Fin 6) (membership : Bool)
  | badWeak (membership : Bool)
  | outsideRoot (idx : Nat)
  deriving DecidableEq

def residents (s : Mask) := species.filter (resident s)
def isSub (s t : Mask) := (residents s).all (resident t)

def failClause (r : Root) : Clause :=
  ((faces.filter (fun s => decide (s ∉ r.vertices))).map (fun s => pos (.chosen s))) ++
  (species.flatMap (fun i => (faces.filter (fun s => decide (s ∈ r.gains i))).map
    (fun s => pos (.bad s i)))) ++ (if r.nonpositive35 then [pos .weak35] else [])

def clause (k : Relative) (q : Query) : Rule → Clause
  | .sign s i => [neg (flag s i true),neg (flag s i false)]
  | .physicalPos s i => if resident s i then [neg (.physical s),pos (flag s i true)] else trivialClause
  | .physicalIff s => pos (.physical s) :: (residents s).map (fun i => neg (flag s i true))
  | .full => [pos (.physical 63)]
  | .face13 => [neg (.physical 13),pos (flag 13 4 true),pos (flag 13 5 true)]
  | .invader s t => if s != t && isSub s t then
      neg (.physical s) :: neg (.physical t) ::
        ((residents t).filter (fun i => !resident s i)).map (fun i => pos (flag s i true))
    else trivialClause
  | .equation s row dir tr => if row.usable then rowClause k s row dir tr else trivialClause
  | .activeNonempty => faces.map (fun s => pos (.active s))
  | .activePhysical s => [neg (.active s),pos (.physical s)]
  | .next s forward => neg (.active s) :: (faces.filter (· != s)).map
      (fun t => pos (if forward then .edge s t else .edge t s))
  | .endpoint s t source => [neg (.edge s t),pos (.active (if source then s else t))]
  | .edgeSign s t i gain => if gain then
      if resident t i && !resident s i then [neg (.edge s t),neg (flag s i false)] else trivialClause
    else if resident s i && !resident t i then [neg (.edge s t),neg (flag t i true)] else trivialClause
  | .choose => faces.map (fun s => pos (.chosen s))
  | .chosenValid s => [neg (.chosen s),pos (if q = .subfaces then .physical s else .active s)]
  | .lossWitness s i membership => [neg (.loss s i), if membership then pos (.chosen s) else pos (flag s i false)]
  | .compensation s i => (if q = .subfaces then [neg (.row i)] else []) ++
      [neg (.chosen s),neg (flag s i true)] ++
      (faces.filter (fun t => !resident t i)).map (fun t => pos (.loss t i))
  | .omit => species.map (fun i => pos (.row i))
  | .facet i s => if resident s i then [neg (.row i),neg (.active s)] else trivialClause
  | .outerChoice => (faces.filter (· != 0)).map (fun t => pos (.outer t))
  | .outerPhysical t => [neg (.outer t),pos (.physical t)]
  | .outerRow t i => if resident t i then [neg (.outer t),pos (.row i)] else trivialClause
  | .outside t s => if s == t || !isSub s t then [neg (.outer t),neg (.chosen s)] else trivialClause
  | .badGain s i membership => [neg (.bad s i), if membership then pos (.chosen s) else neg (flag s i true)]
  | .badWeak membership => [neg .weak35, if membership then pos (.chosen 35) else pos (flag 35 2 true)]
  | .outsideRoot idx => match (ProfileAUVWAtlas.atlas k)[idx]? with
    | some r => failClause r | none => trivialClause

def allowed (q : Query) : Rule → Bool
  | .sign .. | .physicalPos .. | .physicalIff .. | .full | .face13 | .invader .. | .equation .. => true
  | .activeNonempty | .activePhysical .. | .endpoint .. | .edgeSign .. => q != .subfaces
  | .next _ forward => q != .subfaces && (forward || q == .root)
  | .choose | .chosenValid .. | .lossWitness .. => q != .facet
  | .compensation s i => q != .facet && !resident s i
  | .omit | .facet .. => q == .facet
  | .outerChoice | .outerPhysical .. | .outerRow .. | .outside .. => q == .subfaces
  | .badGain .. | .badWeak .. | .outsideRoot .. => q == .root

def Laws (k : Relative) (q : Query) (v : Atom → Prop) : Prop :=
  ∀ rule, allowed q rule = true → satisfied v (clause k q rule)

def dimacs : Sat.Literal → Int
  | .pos n => (n+1 : Nat)
  | .neg n => -((n+1 : Nat) : Int)

def checkLeaf (k : Relative) (q : Query) (rule : Rule) (c : Sat.Clause) : Bool :=
  allowed q rule && (clause k q rule).all (fun l => c.any (fun n => dimacs n == literalCode l))

def valuation (v : Atom → Prop) : Sat.Valuation := fun n => v (decode (n+1))

theorem correspondence (v : Atom → Prop) (a : Lit) (s : Sat.Literal)
    (eq : dimacs s = literalCode a) (truth : model v a) : ¬ (valuation v).neg s := by
  obtain ⟨a,b⟩ := a
  have hpos : 0 < a.code := by cases a <;> simp [Atom.code]
  cases s with
  | pos n =>
    cases b <;> simp [literalCode,dimacs,model] at eq truth
    · omega
    · change ¬¬ v (decode (n+1))
      have hn : n+1 = a.code := by omega
      simpa [hn,decode_code] using truth
  | neg n =>
    cases b <;> simp [literalCode,dimacs,model] at eq truth
    · change ¬ v (decode (n+1))
      have hn : n+1 = a.code := by omega
      simpa [hn,decode_code] using truth
    · omega

def Derivable (k : Relative) (q : Query) (f : Sat.Fmla) : Prop :=
  ∀ v, Laws k q v → (valuation v).satisfies_fmla f

private theorem sat_of_member (v : Sat.Valuation) (c : List Sat.Literal) (a : Sat.Literal)
    (ha : a ∈ c) (ht : ¬v.neg a) : v.satisfies c := by
  induction c with
  | nil => contradiction
  | cons b bs ih =>
    intro hn
    rcases List.mem_cons.mp ha with rfl | hb
    · exact False.elim (ht hn)
    · exact ih hb

theorem leaf (k : Relative) (q : Query) (rule : Rule) (c : Sat.Clause)
    (test : checkLeaf k q rule c = true) : Derivable k q (Sat.Fmla.one c) := by
  intro v laws
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨l,hl,good⟩ := laws rule ok
  obtain ⟨a,ha,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp all l hl)
  have trueLit := correspondence v l a (of_decide_eq_true eq) good
  apply ProfileAProperGraphCommon.satisfy_one
  exact sat_of_member _ _ a ha trueLit

theorem conjunction (k : Relative) (q : Query) (f g : Sat.Fmla)
    (a : Derivable k q f) (b : Derivable k q g) : Derivable k q (Sat.Fmla.and f g) :=
  fun v laws => ProfileAProperGraphCommon.satisfy_and _ _ _ (a v laws) (b v laws)

theorem refute (k : Relative) (q : Query) (f : Sat.Fmla)
    (unsat : f.proof Sat.Clause.nil) (bound : Derivable k q f) (v : Atom → Prop) : ¬Laws k q v :=
  fun laws => unsat _ (bound v laws)

end Maths.SixSpeciesClassification.ProfileAUVWClauses
