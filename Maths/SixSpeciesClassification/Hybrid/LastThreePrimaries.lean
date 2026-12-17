import Maths.SixSpeciesClassification.Hybrid.LastThreeComponent

/-! A single valuation assigns the weak and strict graph flags together
with the chosen support flags for saturation and the six prefix flags.
The graph inputs inspect no chosen support flag. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v u : Nat → Prop}

open Trace414 (GraphRules signedRule permitted Low)
open PortfolioPredecessor (Strict StrictStep)
open ProfileAUVWClauses (clause Lit Rule pos neg decode_code trivialClause)

def pre (i : Species) := 60001 + i.val
def primary (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ) (n : Nat) : Prop :=
  if 60001 ≤ n then ∃ i ∈ Hybrid.chosen B r, n = pre i
  else match ProfileAUVWClauses.decode n with
    | .chosen s => 0 < w (maskFace s.val)
    | _ => PortfolioPredecessor.base B r a n

private theorem codes (x : Atom) : x.code < 60001 := by
  cases x <;> simp only [Atom.code] <;> first | omega | split <;> omega

private theorem unchanged (x : Atom) (h : ∀ s : Mask, x ≠ .chosen s) :
    primary B r a w x.code ↔ PortfolioPredecessor.base B r a x.code := by
  rw [primary,ite_eq_right (not_le.mpr (codes x)),decode_code]
  cases x with
  | chosen s => exact (h s rfl).elim
  | _ => rfl

private theorem untouched (rule : Rule) (ok : permitted rule = true) :
    ∀ l ∈ clause .uvw .facet rule, ∀ s : Mask, l.1 ≠ Atom.chosen s := by
  cases rule with
  | sign s i => simp [clause,neg,flag]
  | physicalIff s => simp [clause,neg,pos,flag]
  | full => simp [clause,pos]
  | activeNonempty => simp [clause,pos]
  | activePhysical s => simp [clause,neg,pos]
  | physicalPos s i =>
    simp only [clause]
    split <;> simp [trivialClause,neg,pos,flag]
  | invader s t =>
    simp only [clause]
    split <;> simp [trivialClause,neg,pos,flag]
    rintro a x _ _ rfl
    simp
  | endpoint s t b => cases b <;> simp [clause,neg,pos]
  | edgeSign s t i b =>
    cases b <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true] <;>
      split <;> simp [trivialClause,neg,pos,flag]
  | next s forward =>
    cases forward <;> simp [clause,neg,pos] <;> rintro a x _ _ rfl <;> simp
  | _ => simp [permitted] at ok

theorem primary_graph (e : Evidence B r a w)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B)) (full : feasible B r Finset.univ) :
    GraphRules (primary B r a w) := by
  intro rule ok
  obtain ⟨l,hl,hit⟩ := e.strong.toWitness.graph pp full rule ok
  refine ⟨l,hl,?_⟩
  obtain ⟨⟨x,b⟩,mem,rfl⟩ := List.mem_map.mp hl
  have eq : primary B r a w x.code ↔ PortfolioPredecessor.base B r a x.code :=
    unchanged x (untouched rule ok (x,b) mem)
  cases b
  · exact fun h => hit (eq.mp h)
  · exact eq.mpr hit

theorem primary_low : Low (primary B r a w) B r := by
  intro n lo hi
  rw [← PortfolioPredecessor.low B r a n lo hi]
  have lt : n < 769 := by omega
  simp only [primary,show ¬60001 ≤ n by omega,ite_false,ProfileAUVWClauses.decode,lt,ite_true]

theorem primary_active (s : Mask) :
    primary B r a w (Atom.active s).code ↔ a (maskFace s.val) :=
  (unchanged _ (by simp)).trans (PortfolioPredecessor.active B r a s)

theorem primary_allowed (e : Evidence B r a w) :
    WallClauses.Active (primary B r a w) B r := by
  intro s hs
  exact (e.strong.visible _ ((primary_active s).mp hs)).1

theorem primary_edge (s t : Mask) :
    primary B r a w (Atom.edge s t).code ↔ StrictStep B r a (maskFace s.val) (maskFace t.val) :=
  (unchanged _ (by simp)).trans (PortfolioPredecessor.edge B r a s t)

theorem primary_pre (i : Species) : primary B r a w (pre i) ↔ i ∈ Hybrid.chosen B r := by
  simp only [primary,pre,Nat.le_add_right,ite_true,Nat.add_left_cancel_iff,← Fin.ext_iff]
  simp

theorem primary_binds (pp : PrincipalGrowth.PrincipalPositive 6 (-B)) :
    Binds B r w (primary B r a w) := by
  apply (base_binds pp r w a).of_agree
  intro n hn
  rw [primary,ite_eq_right (by omega),base,PortfolioPredecessor.base]
  simp only [ProfileAUVWClauses.decode,show n < 961 by omega,ite_true]
  split_ifs <;> rfl

theorem primary_strict (e : Evidence B r a w)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B)) : Strict (primary B r a w) := by
  have prior := e.strong.toWitness.strict pp
  constructor
  · intro h
    exact prior.nonempty ((unchanged _ (by simp)).mp h)
  · intro s t i ht hs edge
    apply (unchanged _ (by simp [flag])).mpr
    exact prior.gain s t i ht hs ((unchanged _ (by simp)).mp edge)
  · intro s t sub edge
    exact prior.fresh s t sub ((unchanged _ (by simp)).mp edge)

structure Primaries (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ)
    (v : Nat → Prop) : Prop where
  binds : Binds B r w v
  active : ∀ s : Mask, v (Atom.active s).code ↔ a (maskFace s.val)
  edge : ∀ s t : Mask, v (Atom.edge s t).code ↔ StrictStep B r a (maskFace s.val) (maskFace t.val)
  ordered : ∀ i, v (pre i) ↔ i ∈ Hybrid.chosen B r

theorem primaries (pp : PrincipalGrowth.PrincipalPositive 6 (-B)) :
    Primaries B r a w (primary B r a w) :=
  ⟨primary_binds pp,primary_active,primary_edge,primary_pre⟩

theorem Primaries.of_agree (h : Primaries B r a w v) (same : ∀ n < 60501, u n ↔ v n) :
    Primaries B r a w u := by
  exact ⟨h.binds.of_agree fun n hn => same n (by omega),
    fun s => (same _ (lt_trans (codes _) (by decide))).trans (h.active s),
    fun s t => (same _ (lt_trans (codes _) (by decide))).trans (h.edge s t),
    fun i => (same _ (show pre i < 60501 by unfold pre; omega)).trans (h.ordered i)⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``primary_graph,``primary_low,``primary_active,``primary_allowed,``primary_edge,``primary_pre,``primary_binds,``primary_strict,``primaries,``Primaries.of_agree] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
