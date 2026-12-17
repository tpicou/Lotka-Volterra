import Maths.SixSpeciesClassification.Hybrid.LastThreeTree

/-! The actual connected-component witness supplies a shared root,
two trees and all short lexicographic comparisons. Clauses for a
direction of a path always refer to the original strict edge. -/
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

namespace Tree
open PortfolioPredecessor (StrictStep)

inductive Rule where
  | someRoot
  | active (s : Vertex)
  | unique (s t : Vertex)
  | edge (rev : Bool) (s t : Vertex)
  | ge (rev : Bool) (s t : Vertex) (k : Fin 5)
  | both (rev : Bool) (s t : Vertex) (k : Fin 5)
  | neither (rev : Bool) (s t : Vertex) (k : Fin 5)
  | last (rev : Bool) (s t : Vertex) (source : Bool)
  | step (rev : Bool) (s : Vertex)

def edge (rev : Bool) (s t : Vertex) : Nat :=
  if rev then (Atom.edge (mask t) (mask s)).code else (Atom.edge (mask s) (mask t)).code

def valid : Rule → Bool
  | .someRoot | .active _ | .step .. => true
  | .unique s t | .edge _ s t | .ge _ s t _ | .both _ s t _ | .neither _ s t _ |
    .last _ s t _ => s != t

def row (d : Layout) : Rule → List Literal
  | .someRoot => (List.finRange 63).map fun s => (id d (.root s),true)
  | .active s => [(id d (.root s),false),((Atom.active (mask s)).code,true)]
  | .unique s t => [(id d (.root s),false),(id d (.root t),false)]
  | .edge rev s t => [(id d (.cmp rev s t 5),false),(edge rev s t,true)]
  | .ge rev s t k =>
    [(id d (.cmp rev s t k.succ),false),(id d (.digit rev s k.succ),true),
     (id d (.digit rev t k.succ),false)]
  | .both rev s t k =>
    [(id d (.cmp rev s t k.succ),false),(id d (.digit rev s k.succ),false),
     (id d (.digit rev t k.succ),false),(id d (.cmp rev s t k.castSucc),true)]
  | .neither rev s t k =>
    [(id d (.cmp rev s t k.succ),false),(id d (.digit rev s k.succ),true),
     (id d (.digit rev t k.succ),true),(id d (.cmp rev s t k.castSucc),true)]
  | .last rev s t source =>
    [(id d (.cmp rev s t 0),false),
     (id d (.digit rev (if source then s else t) 0),source)]
  | .step rev s =>
    ((Atom.active (mask s)).code,false) :: (id d (.root s),true) ::
    ((List.finRange 63).filter fun t => t != s).map fun t => (id d (.cmp rev s t 5),true)

theorem vertex_of_active (h : Strong B r a) {S : Face} (hs : a S) :
    ∃ s : Vertex, state s = S := by
  obtain ⟨m,eq⟩ := ProfileAStateSupport.maskFace_surjective S
  change maskFace m.val = S at eq
  have live := Trace414.WeakReal.listed B r a h.toWitness.family m (eq.symm ▸ hs)
  exact ⟨⟨m.val,ProfileAUVWInterpretation.mem_faces.mp live⟩,eq⟩

variable {d : Layout} {b : Vertex}

private theorem step_sound (e : Strong B r a) (p : Primaries B r a w v) (hb : a (state b))
    (flags : Interprets d B r a b v) (rev : Bool) (s : Vertex) :
    Sat v (row d (.step rev s)) := by
  rw [row,sat_cons,sat_cons,negative,positive]
  by_cases hs : a (state s)
  · by_cases he : s = b
    · exact Or.inr (Or.inl ((flags (.root s) trivial).mpr he))
    · have diff : state s ≠ state b := by
        intro eq
        have same : mask s = mask b := ProfileAStateSupport.maskFace_injective eq
        exact he (Fin.ext (congrArg (fun x : Mask => x.val) same))
      obtain ⟨T,edge,lt⟩ := parent e hb hs rev diff
      have ht : a T := by
        cases rev
        · exact edge.2.1
        · exact edge.1
      obtain ⟨t,eq⟩ := vertex_of_active e ht
      rw [← eq] at edge lt
      have ne : s ≠ t := by
        rintro rfl
        exact lt_irrefl _ lt
      refine Or.inr (Or.inr ⟨(id d (.cmp rev s t 5),true),List.mem_map.mpr ⟨t,
        List.mem_filter.mpr ⟨List.mem_finRange _,bne_iff_ne.mpr ne.symm⟩,rfl⟩,?_⟩)
      exact (flags (.cmp rev s t 5) ne).mpr ⟨edge,(greatest _ _).mpr lt⟩
  · exact Or.inl (fun hit => hs ((p.active (mask s)).mp hit))

theorem row_sound (e : Strong B r a) (p : Primaries B r a w v) (hb : a (state b))
    (flags : Interprets d B r a b v) (q : Rule) (ok : valid q = true) :
    Sat v (row d q) := by
  have digit (rev : Bool) (s : Vertex) (k : Level) :
      v (id d (.digit rev s k)) ↔ high (rank B r a b rev s) k :=
    flags (.digit rev s k) trivial
  have cmp (rev : Bool) (s t : Vertex) (k : Level) (diff : s ≠ t) :
      v (id d (.cmp rev s t k)) ↔ oriented B r a rev (state s) (state t) ∧
      greater (rank B r a b rev s) (rank B r a b rev t) k :=
    flags (.cmp rev s t k) diff
  cases q with
  | someRoot =>
    exact ⟨(id d (.root b),true), List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩,
      (flags (.root b) trivial).mpr rfl⟩
  | active s =>
    simp only [row,sat_cons,sat_nil,or_false,negative,positive]
    refine or_iff_not_imp_left.mpr fun h => (p.active (mask s)).mpr ?_
    have same : s = b := (flags (.root s) trivial).mp (not_not.mp h)
    subst s
    exact hb
  | unique s t =>
    simp only [row,sat_cons,sat_nil,or_false,negative]
    refine or_iff_not_imp_left.mpr fun h ht => ?_
    have same : s = b := (flags (.root s) trivial).mp (not_not.mp h)
    have same' : t = b := (flags (.root t) trivial).mp ht
    exact (bne_iff_ne.mp ok) (same.trans same'.symm)
  | edge rev s t =>
    simp only [row,sat_cons,sat_nil,or_false,negative,positive]
    refine or_iff_not_imp_left.mpr fun h => ?_
    have E := ((cmp rev s t 5 (bne_iff_ne.mp ok)).mp (not_not.mp h)).1
    cases rev
    · exact (p.edge (mask s) (mask t)).mpr E
    · exact (p.edge (mask t) (mask s)).mpr E
  | ge rev s t k =>
    simp only [row,sat_cons,sat_nil,or_false,negative,positive,digit]
    refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_right.mpr fun h' => ?_
    exact monotone ((cmp rev s t _ (bne_iff_ne.mp ok)).mp (not_not.mp h)).2 (not_not.mp h')
  | both rev s t k =>
    simp only [row,sat_cons,sat_nil,or_false,negative,positive,digit]
    refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun x =>
      or_iff_not_imp_left.mpr fun y => ?_
    have E := (cmp rev s t k.succ (bne_iff_ne.mp ok)).mp (not_not.mp h)
    exact (cmp rev s t k.castSucc (bne_iff_ne.mp ok)).mpr
      ⟨E.1,down E.2 (iff_of_true (not_not.mp x) (not_not.mp y))⟩
  | neither rev s t k =>
    simp only [row,sat_cons,sat_nil,or_false,negative,positive,digit]
    refine or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr fun x =>
      or_iff_not_imp_left.mpr fun y => ?_
    have E := (cmp rev s t k.succ (bne_iff_ne.mp ok)).mp (not_not.mp h)
    exact (cmp rev s t k.castSucc (bne_iff_ne.mp ok)).mpr ⟨E.1,down E.2 (iff_of_false x y)⟩
  | last rev s t source =>
    simp only [row,sat_cons,sat_nil,or_false,negative]
    refine or_iff_not_imp_left.mpr fun h => ?_
    have L := lowest ((cmp rev s t 0 (bne_iff_ne.mp ok)).mp (not_not.mp h)).2
    cases source
    · exact fun hit => L.2 ((digit rev t 0).mp hit)
    · exact (digit rev s 0).mpr L.1
  | step rev s => exact step_sound e p hb flags rev s
end Tree

open Lean Elab Command in
run_cmd do
  for decl in #[``Tree.vertex_of_active,``Tree.step_sound,``Tree.row_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
