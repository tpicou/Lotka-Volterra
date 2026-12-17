import Maths.SixSpeciesClassification.Hybrid.PortfolioWitness

/-! Keep the determinant and activity assignment on all lower variables.
Override only the edge variables, using strict gains even when some
coefficients or invasion rates vanish. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor

open Maths.Counterexample Trace414
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWInterpretation (isSub_iff)
open ProfileAUVWClauses
open AveragedFamilyClauses (holds)

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def Incoming (v : Nat → Prop) : Prop :=
  ∀ s : Mask, ∃ l ∈ signedRule (.next s false), holds v l

structure Strict (v : Nat → Prop) : Prop where
  nonempty : ¬ v (Atom.active 0).code
  gain : ∀ (s t : Mask) (i : Species), resident t i = true → resident s i = false →
    v (Atom.edge s t).code → v (flag s i true).code
  fresh : ∀ s t : Mask, isSub t s = true → ¬ v (Atom.edge s t).code

def base (B : Interaction) (r : State) (a : Face → Prop) (n : Nat) : Prop :=
  match decode n with
  | .edge s t => StrictStep B r a (maskFace s.val) (maskFace t.val)
  | _ => WeakReal.base B r a n

variable {B : Interaction} {r : State} {a : Face → Prop}

private def read (B : Interaction) (r : State) (a : Face → Prop) (x : Atom) : Prop :=
  base B r a x.code

theorem low (B : Interaction) (r : State) (a : Face → Prop) : Low (base B r a) B r := by
  intro n lo hi
  have hn : n < 769 := by omega
  rw [← WeakReal.low B r a n lo hi]
  simp only [base,decode,hn,ite_true]

theorem active (B : Interaction) (r : State) (a : Face → Prop) (s : Mask) :
    base B r a (Atom.active s).code ↔ a (maskFace s.val) := by
  simp only [base,decode_code]
  exact WeakReal.active B r a s

theorem edge (B : Interaction) (r : State) (a : Face → Prop) (s t : Mask) :
    base B r a (Atom.edge s t).code ↔ StrictStep B r a (maskFace s.val) (maskFace t.val) := by
  simp only [base,decode_code]

theorem Witness.allowed (h : Witness B r a) : WallClauses.Active (base B r a) B r := by
  intro s hs
  exact (h.visible _ ((active B r a s).mp hs)).1

theorem Witness.strict (h : Witness B r a)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) : Strict (base B r a) := by
  constructor
  · intro h0
    obtain ⟨_,e⟩ := h.backward _ ((active B r a 0).mp h0)
    obtain ⟨i,hi,_⟩ := h.gains principal e
    rw [show maskFace (0 : Mask).val = ∅ by decide +kernel] at hi
    exact Finset.notMem_empty i hi
  · intro s t i ht hs he
    have out : i ∉ maskFace s.val := by simp [present_iff,hs]
    have gain := ((edge B r a s t).mp he).2.2.2.1 i ((present_iff t i).mpr ht) out
    have hp : WeakReal.val B r a (flag s i true) :=
      (WeakReal.rate_test B r a principal s i out true).mpr gain
    simpa only [base,flag,decode_code,WeakReal.val] using hp
  · intro s t sub he
    obtain ⟨i,hi,ho⟩ := h.gains principal ((edge B r a s t).mp he)
    exact ho ((isSub_iff t s).mp sub hi)

/-- All unchanged weak-graph rules use edge variables only negatively.
Their witnesses remain valid when the assigned edge set shrinks. -/
private def safe (l : Lit) : Prop :=
  ∀ s t : Mask, l.1 = Atom.edge s t → l.2 = false

private theorem safe_rule (rule : Rule) (ok : permitted rule = true)
    (other : ∀ s, rule ≠ .next s true) :
    ∀ l ∈ clause .uvw .facet rule, safe l := by
  cases rule with
  | next s forward =>
    cases forward with
    | false => simp [permitted] at ok
    | true => exact (other s rfl).elim
  | sign s i => simp [clause,safe,neg,flag]
  | physicalIff s => simp [clause,safe,neg,pos,flag]
  | full => simp [clause,safe,pos]
  | activeNonempty => simp [clause,safe,pos]
  | activePhysical s => simp [clause,safe,neg,pos]
  | physicalPos s i =>
    simp only [clause]
    split <;> simp [safe,trivialClause,neg,pos,flag]
  | invader s t =>
    simp only [clause]
    split <;> simp [safe,trivialClause,neg,pos,flag]
    rintro a x _ _ rfl s' t'
    simp
  | endpoint s t b =>
    cases b <;> simp [clause,safe,neg,pos]
  | edgeSign s t i b =>
    cases b <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true] <;>
      split <;> simp [safe,trivialClause,neg,pos,flag]
  | _ => simp [permitted] at ok

private theorem transfer {l : Lit} (ok : safe l) (h : model (WeakReal.val B r a) l) :
    model (read B r a) l := by
  rcases l with ⟨atom,b⟩
  cases atom with
  | edge s t =>
    have hb : b = false := ok s t rfl
    subst b
    change ¬ WeakReal.val B r a (.edge s t) at h
    change ¬ base B r a (Atom.edge s t).code
    intro e
    exact h ((WeakReal.edge B r a s t).mpr ((edge B r a s t).mp e).weak)
  | _ => simpa only [model,read,base,decode_code,WeakReal.val] using h

private theorem next_sat (h : Witness B r a) (s : Mask) (forward : Bool) :
    ∃ l ∈ signedRule (.next s forward), holds (base B r a) l := by
  classical
  suffices satisfied (read B r a) (clause .uvw .facet (.next s forward)) by
    obtain ⟨l,hl,hit⟩ := this
    exact ⟨(l.1.code,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,hit⟩
  by_cases hs : a (maskFace s.val)
  · obtain ⟨T,ht,ne,e⟩ : ∃ T, a T ∧ T ≠ maskFace s.val ∧
        (if forward then StrictStep B r a (maskFace s.val) T
          else StrictStep B r a T (maskFace s.val)) := by
      cases forward with
      | false =>
        obtain ⟨T,e⟩ := h.backward _ hs
        exact ⟨T,e.1,e.2.2.1,e⟩
      | true =>
        obtain ⟨T,e⟩ := h.forward _ hs
        exact ⟨T,e.2.1,e.2.2.1.symm,e⟩
    obtain ⟨t,eq⟩ := ProfileAStateSupport.maskFace_surjective T
    rw [← eq] at ht ne e
    have diff : t ≠ s := by
      intro same
      subst t
      exact ne rfl
    have listed := WeakReal.listed B r a h.family t ht
    refine ⟨pos (if forward then Atom.edge s t else Atom.edge t s),
      List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨t,List.mem_filter.mpr ⟨listed,bne_iff_ne.mpr diff⟩,rfl⟩),?_⟩
    cases forward with
    | false => exact (edge B r a t s).mpr e
    | true => exact (edge B r a s t).mpr e
  · exact ⟨neg (.active s),List.mem_cons_self,fun h => hs ((active B r a s).mp h)⟩

theorem Witness.incoming (h : Witness B r a) : Incoming (base B r a) :=
  fun s => next_sat h s false

theorem Witness.graph (h : Witness B r a)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (full : feasible B r Finset.univ) :
    GraphRules (base B r a) := by
  intro rule ok
  by_cases other : ∀ s, rule ≠ .next s true
  · obtain ⟨l,hl,hit⟩ := WeakReal.semantic B r a principal full h.family rule ok
    exact ⟨(l.1.code,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,transfer (safe_rule rule ok other l hl) hit⟩
  · push Not at other
    obtain ⟨s,rfl⟩ := other
    exact next_sat h s true

open Lean Elab Command in
run_cmd do
  for decl in #[``low,``Witness.allowed,``Witness.strict,``Witness.incoming,``Witness.graph] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor
