import Maths.SixSpeciesClassification.Hybrid.Trace414Weak
import Maths.SixSpeciesClassification.Hybrid.WallGraph
import Maths.SixSpeciesClassification.ProfileAUVWInterpretation

/-! The weak graph and the determinant clauses use one assignment.
A positive rate flag denotes a strict positive determinant. A negative
rate flag denotes a strict negative determinant. Both flags are false at
zero, so an edge only needs the weak inequalities at its endpoints. -/
namespace Maths.SixSpeciesClassification.Hybrid.Trace414
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWInterpretation (mem_faces mem_residents isSub_iff)
open ProfileAUVWClauses
noncomputable section

namespace WeakReal

/-- The truth of an edge requires no choice of a successor function. -/
def Step (B : Interaction) (r : State) (a : Face → Prop) (S T : Face) : Prop :=
  a S ∧ a T ∧ S ≠ T ∧
  (∀ i, i ∈ T → i ∉ S → 0 ≤ rate B r S i) ∧
  (∀ i, i ∈ S → i ∉ T → rate B r T i ≤ 0)

structure Family (B : Interaction) (r : State) (a : Face → Prop) : Prop where
  live : ∃ S, a S
  proper : ∀ S, a S → S ≠ Finset.univ
  physical : ∀ S, a S → feasible B r S
  visible : ∀ S, a S → MinorFaces.Allowed B r S
  successor : ∀ S, a S → ∃ T, Step B r a S T

variable (B : Interaction) (r : State) (a : Face → Prop)

private def readAtom (n : Nat) : Atom → Prop
  | .physical s => feasible B r (maskFace s.val)
  | .active s => a (maskFace s.val)
  | .edge s t => Step B r a (maskFace s.val) (maskFace t.val)
  | _ => MinorIncidence.atomTruth B r n

/-- Numbers 1 through 768 have precisely the determinant interpretation
used by the Cramer block, including even the unused resident slots. -/
def base (n : Nat) : Prop :=
  readAtom B r a n (ProfileAUVWClauses.decode n)

def val (atom : Atom) : Prop := base B r a atom.code

theorem low : Low (base B r a) B r := by
  intro n _ hi
  have hn : n < 769 := by omega
  simp only [base,ProfileAUVWClauses.decode,hn,ite_true,readAtom]

theorem physical (s : Mask) :
    val B r a (.physical s) ↔ feasible B r (maskFace s.val) := by
  simp only [val,base,decode_code,readAtom]

theorem active (s : Mask) : val B r a (.active s) ↔ a (maskFace s.val) := by
  simp only [val,base,decode_code,readAtom]

theorem edge (s t : Mask) :
    val B r a (.edge s t) ↔ Step B r a (maskFace s.val) (maskFace t.val) := by
  simp only [val,base,decode_code,readAtom]

theorem active_allowed (h : Family B r a) : WallClauses.Active (base B r a) B r := by
  intro s hs
  exact h.visible _ ((active B r a s).mp hs)

private theorem absent (s : Mask) (i : Species) :
    i ∉ maskFace s.val ↔ resident s i = false := by
  simp [present_iff]

/-- The two encodings use opposite Boolean conventions. Both erase
the same bit before assigning a one-based rate number. -/
theorem flag_code (s : Mask) (i : Species) (positive : Bool) :
    (flag s i positive).code = MinorIncidence.atom s i (!positive) := by
  have same : s.val - (if resident s i then 2 ^ i.val else 0) = MinorIncidence.erase s i := by
    by_cases hi : resident s i = true <;> simp [MinorIncidence.erase,present_iff,hi]
  have erased : (ProfileAUVWGeometry.erase s i).val = MinorIncidence.erase s i := by
    change (s.val - (if resident s i then 2 ^ i.val else 0)) % 64 = _
    rw [same,Nat.mod_eq_of_lt (MinorIncidence.erase_lt s i)]
  cases positive <;> simp [flag,Atom.code,erased,MinorIncidence.atom]

theorem flag_test (s : Mask) (i : Species) (positive : Bool) :
    val B r a (flag s i positive) ↔
      MinorSigns.strict (MinorSigns.value B r
        (Function.update (MinorSigns.basisColumns (maskFace s.val)) i 12)) (!positive) := by
  rw [val,flag_code]
  exact MinorIncidence.atoms_of_lower (low B r a) s i (!positive)

theorem exclusive (s : Mask) (i : Species) :
    ¬ (val B r a (flag s i true) ∧ val B r a (flag s i false)) := by
  rw [flag_test,flag_test]
  exact MinorSigns.strict_exclusive _

variable (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
include principal

theorem physical_flags (s : Mask) :
    val B r a (.physical s) ↔ ∀ i, resident s i = true → val B r a (flag s i true) := by
  rw [physical,MinorSigns.feasible_iff B r principal]
  constructor
  · intro h i hi
    exact (flag_test B r a s i true).mpr (h i ((present_iff s i).mpr hi))
  · intro h i hi
    exact (flag_test B r a s i true).mp (h i ((present_iff s i).mp hi))

theorem rate_test (s : Mask) (i : Species) (missing : i ∉ maskFace s.val)
    (positive : Bool) :
    val B r a (flag s i positive) ↔ MinorSigns.strict (rate B r (maskFace s.val) i) (!positive) :=
  (flag_test B r a s i positive).trans
    (MinorSigns.rate_strict B r principal _ i missing (!positive)).symm

/-- The larger physical face is the first input to SubfaceInvader. -/
theorem invader (s t : Mask) (different : s ≠ t) (sub : isSub s t = true)
    (hs : val B r a (.physical s)) (ht : val B r a (.physical t)) :
    ∃ i, (resident t i = true ∧ resident s i = false) ∧ val B r a (flag s i true) := by
  have proper : maskFace s.val ⊂ maskFace t.val :=
    Finset.ssubset_iff_subset_ne.mpr ⟨(isSub_iff s t).mp sub,
      fun e => different (ProfileAStateSupport.maskFace_injective e)⟩
  obtain ⟨i,hit,his,gain⟩ := subface_invader_of_principal B r principal _ _
    ((physical B r a t).mp ht) ((physical B r a s).mp hs) proper
  exact ⟨i,⟨(present_iff t i).mp hit,(absent s i).mp his⟩,
    (rate_test B r a principal s i his true).mpr gain⟩

theorem gain_flag (s t : Mask) (i : Species) (ht : resident t i = true)
    (hs : resident s i = false) (e : val B r a (.edge s t)) :
    ¬ val B r a (flag s i false) := by
  have missing := (absent s i).mpr hs
  have nonneg := ((edge B r a s t).mp e).2.2.2.1 i ((present_iff t i).mpr ht) missing
  exact fun bad => nonneg.not_gt ((rate_test B r a principal s i missing false).mp bad)

theorem loss_flag (s t : Mask) (i : Species) (hs : resident s i = true)
    (ht : resident t i = false) (e : val B r a (.edge s t)) :
    ¬ val B r a (flag t i true) := by
  have missing := (absent t i).mpr ht
  have nonpos := ((edge B r a s t).mp e).2.2.2.2 i ((present_iff s i).mpr hs) missing
  exact fun bad => nonpos.not_gt ((rate_test B r a principal t i missing true).mp bad)

omit principal

theorem full_mask : maskFace (63 : Mask).val = Finset.univ := by decide +kernel

theorem listed (h : Family B r a) (s : Mask) (hs : a (maskFace s.val)) :
    s ∈ faces := by
  apply mem_faces.mpr
  by_contra bad
  have bound : s.val < 64 := s.isLt
  have eql : s = 63 := Fin.ext (by change s.val = 63; omega)
  subst s
  exact h.proper _ hs full_mask

theorem nonempty (h : Family B r a) : ∃ s ∈ faces, val B r a (.active s) := by
  obtain ⟨S,hS⟩ := h.live
  obtain ⟨s,eq⟩ := ProfileAStateSupport.maskFace_surjective S
  rw [← eq] at hS
  exact ⟨s,listed B r a h s hS,(active B r a s).mpr hS⟩

theorem outgoing (h : Family B r a) (s : Mask) (hs : val B r a (.active s)) :
    ∃ t, (t ∈ faces ∧ t ≠ s) ∧ val B r a (.edge s t) := by
  obtain ⟨T,hT⟩ := h.successor _ ((active B r a s).mp hs)
  obtain ⟨t,eq⟩ := ProfileAStateSupport.maskFace_surjective T
  rw [← eq] at hT
  have ne : t ≠ s := by
    intro same
    subst t
    exact hT.2.2.1 rfl
  exact ⟨t,⟨listed B r a h t hT.2.1,ne⟩,(edge B r a s t).mpr hT⟩

private theorem sat_cons (v : Atom → Prop) (l : Lit) (c : Clause) :
    satisfied v (l::c) ↔ model v l ∨ satisfied v c := by
  simp [satisfied]

private theorem sat_map {α : Type} (v : Atom → Prop) (f : α → Lit) (xs : List α) :
    satisfied v (xs.map f) ↔ ∃ x ∈ xs, model v (f x) := by
  simp [satisfied]

private theorem sat_nil (v : Atom → Prop) : ¬satisfied v [] := by
  simp [satisfied]

private theorem positive_lit (v : Atom → Prop) (x : Atom) : model v (pos x) ↔ v x := Iff.rfl
private theorem negative_lit (v : Atom → Prop) (x : Atom) : model v (neg x) ↔ ¬v x := Iff.rfl

private theorem sat_trivial (v : Atom → Prop) : satisfied v trivialClause := by
  classical
  simp [satisfied,trivialClause,model,pos,neg,em]

include principal

set_option maxHeartbeats 1500000 in
/-- Exactly the ten rule families permitted by the checked trace. -/
theorem semantic (full : feasible B r Finset.univ) (h : Family B r a)
    (rule : Rule) (ok : permitted rule = true) :
    satisfied (val B r a) (clause .uvw .facet rule) := by
  classical
  cases rule with
  | sign s i =>
    simp only [clause,sat_cons,sat_nil,or_false,negative_lit]
    by_cases p : val B r a (flag s i true)
    · exact Or.inr (fun n => exclusive B r a s i ⟨p,n⟩)
    · exact Or.inl p
  | physicalPos s i =>
    by_cases hi : resident s i = true
    · simp only [clause,hi,ite_true,sat_cons,sat_nil,or_false,negative_lit,positive_lit]
      by_cases hs : val B r a (.physical s)
      · exact Or.inr ((physical_flags B r a principal s).mp hs i hi)
      · exact Or.inl hs
    · simpa only [clause,hi,Bool.false_eq_true,ite_false] using sat_trivial (val B r a)
  | physicalIff s =>
    simp only [clause,sat_cons,sat_map,positive_lit,negative_lit,mem_residents]
    by_cases hs : val B r a (.physical s)
    · exact Or.inl hs
    · right
      by_contra denied
      apply hs
      apply (physical_flags B r a principal s).mpr
      intro i hi
      by_contra missing
      exact denied ⟨i,hi,missing⟩
  | full =>
    simp only [clause,sat_cons,sat_nil,or_false,positive_lit,physical,full_mask]
    exact full
  | invader s t =>
    by_cases test : (s != t && isSub s t) = true
    · obtain ⟨ne,sub⟩ := Bool.and_eq_true_iff.mp test
      simp only [clause,test,ite_true,sat_cons,sat_map,negative_lit,positive_lit,
        List.mem_filter,mem_residents,Bool.not_eq_true']
      by_cases hs : val B r a (.physical s)
      · by_cases ht : val B r a (.physical t)
        · exact Or.inr (Or.inr (invader B r a principal s t (bne_iff_ne.mp ne) sub hs ht))
        · exact Or.inr (Or.inl ht)
      · exact Or.inl hs
    · simpa only [clause,test,Bool.false_eq_true,ite_false] using sat_trivial (val B r a)
  | activeNonempty =>
    simp only [clause,sat_map,positive_lit]
    exact nonempty B r a h
  | activePhysical s =>
    simp only [clause,sat_cons,sat_nil,or_false,negative_lit,positive_lit,active,physical]
    by_cases hs : a (maskFace s.val)
    · exact Or.inr (h.physical _ hs)
    · exact Or.inl hs
  | next s forward =>
    cases forward with
    | false => simp [permitted] at ok
    | true =>
      simp only [clause,sat_cons,negative_lit,sat_map,positive_lit,ite_true,
        List.mem_filter,bne_iff_ne]
      by_cases hs : val B r a (.active s)
      · exact Or.inr (outgoing B r a h s hs)
      · exact Or.inl hs
  | endpoint s t source =>
    simp only [clause,sat_cons,sat_nil,or_false,negative_lit,positive_lit,edge,active]
    by_cases e : Step B r a (maskFace s.val) (maskFace t.val)
    · right
      cases source
      · exact e.2.1
      · exact e.1
    · exact Or.inl e
  | edgeSign s t i gain =>
    cases gain <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true]
    all_goals split
    any_goals exact sat_trivial _
    all_goals
      rename_i hit
      obtain ⟨present,missing⟩ := Bool.and_eq_true_iff.mp hit
      simp only [Bool.not_eq_true'] at missing
      simp only [sat_cons,sat_nil,or_false,negative_lit]
      by_cases e : val B r a (.edge s t)
      · right
        first
        | exact gain_flag B r a principal s t i present missing e
        | exact loss_flag B r a principal s t i present missing e
      · exact Or.inl e
  | _ => simp [permitted] at ok

theorem graph (full : feasible B r Finset.univ) (h : Family B r a) :
    GraphRules (base B r a) := by
  intro rule ok
  obtain ⟨l,hl,hit⟩ := semantic B r a principal full h rule ok
  exact ⟨(l.1.code,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,hit⟩

end WeakReal

/-- No coordinate normalization or absence of zero rates is assumed.
The same assignment is used by the weak graph, walls and Cramer links. -/
theorem exists_base {B : Interaction} {r : State}
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (full : feasible B r Finset.univ)
    (weak : WallGraph.WeakWitness B r (MinorFaces.Allowed B r)) :
    ∃ v : Nat → Prop, Low v B r ∧ WallClauses.Active v B r ∧ GraphRules v := by
  obtain ⟨a,live,step⟩ := weak
  have h : WeakReal.Family B r a := by
    refine ⟨live,fun S hs => (step S hs).2.1,fun S hs => (step S hs).2.2.1,
      fun S hs => (step S hs).2.2.2.1,?_⟩
    intro S hs
    obtain ⟨T,ht,ne,gain,loss⟩ := (step S hs).2.2.2.2
    exact ⟨T,hs,ht,ne,gain,loss⟩
  exact ⟨WeakReal.base B r a,WeakReal.low B r a,WeakReal.active_allowed B r a h,
    WeakReal.graph B r a principal full h⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``WeakReal.low,``WeakReal.flag_code,``WeakReal.graph,``exists_base] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.Trace414
