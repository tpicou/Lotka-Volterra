import Maths.SixSpeciesClassification.CondensedReturnRules

/-! A marked edge of the union of return paths. Each arrow lies on a proper
face, but different arrows need not have a common omitted species. -/
namespace Maths.SixSpeciesClassification.CondensedReturns
open FamilyFaceGeometry FamilyFaceOrders Averaged4eInterpretation ProfileAUVWMixtures ProfileAUVWClauses
open ProfileAUVWInterpretation (Witness mem_faces mem_species mem_residents isSub_iff)
open ProfileARowCertificates (maskFace)
open Averaged4eClauses (input)
open AveragedFamilyClauses (Check Literal holds)
open CondensedFacetRules (pattern)
variable {P : Type} [Family P]

structure Circuit (p : P) where
  active : Mask → Prop
  edge : Mask → Mask → Prop
  source : Mask
  target : Mask
  picked : edge source target
  bounded : ∀ s, active s → s.val < 63
  realized : ∀ s, active s → physical p s
  outgoing : ∀ s, active s → ∃ t, edge s t
  incoming : ∀ s, active s → ∃ t, edge t s
  ends : ∀ s t, edge s t → active s ∧ active t ∧ s ≠ t
  common : ∀ s t, edge s t → (s.val ||| t.val) ≠ 63
  gain : ∀ s t, edge s t → ∀ i, resident t i = true → resident s i = false → 0 < coordAt p s i
  loss : ∀ s t, edge s t → ∀ i, resident s i = true → resident t i = false → coordAt p t i ≤ 0

namespace Circuit
variable {p : P} (g : Circuit p) (rs : List Record)

private def witness : Witness := ⟨g.active,fun _ => False,fun _ => False,0⟩
private def side (b : Bool) := if b then g.target else g.source

private def val (n : Nat) : Prop :=
  if n < 961 ∨ 8193 ≤ n then truth (fun _ => false) p g.witness n
  else if n < 6001 then match decode n with
    | .edge s t => g.edge s t
    | _ => False
  else if n < 6101 then n = selector false g.source
  else if n < 6201 then n = selector true g.target
  else (rs[(n-6201)/2]?.getD default).contains (g.side (decide ((n-6201)%2 = 1)))

private def atom (a : Atom) : Prop := g.val rs a.code

private theorem small_flag (s : Mask) (i : Fin 6) (b : Bool) : (flag s i b).code < 961 := by
  have h := (ProfileAUVWGeometry.erase s i).isLt
  cases b <;> simp [flag,Atom.code] <;> omega

private theorem vFlag (hp : Good p) (s : Mask) (i : Fin 6) (b : Bool) :
    g.atom rs (flag s i b) ↔ if b then 0 < coordAt p s i else coordAt p s i < 0 := by
  rw [atom,val,ite_eq_left (Or.inl (small_flag s i b)),truth_old,interp_flag p hp]

private theorem vPhysical (s : Mask) : g.atom rs (.physical s) ↔ physical p s := by
  have h : (Atom.physical s).code < 961 := by simp [Atom.code]; omega
  rw [atom,val,ite_eq_left (Or.inl h),truth_old]
  rfl

private theorem vActive (s : Mask) : g.atom rs (.active s) ↔ g.active s := by
  have h : (Atom.active s).code < 961 := by simp [Atom.code]; omega
  rw [atom,val,ite_eq_left (Or.inl h),truth_old]
  rfl

private theorem vEdge (s t : Mask) : g.atom rs (.edge s t) ↔ g.edge s t := by
  have h : 961 ≤ (Atom.edge s t).code ∧ (Atom.edge s t).code < 6001 := by simp [Atom.code]; omega
  rw [atom,val,ite_eq_right (by omega),ite_eq_left h.2,decode_code]

private theorem vSelect (b : Bool) (s : Mask) : g.val rs (selector b s) ↔ s = g.side b := by
  cases b <;> simp [selector,side,val,Fin.ext_iff] <;> split_ifs <;> omega

private theorem vGate (k : Fin 128) (b : Bool) :
    g.val rs (gate k b) ↔ (rs[k.val]?.getD default).contains (g.side b) := by
  have h : 6201 ≤ gate k b ∧ gate k b < 8193 := by cases b <;> simp [gate] <;> omega
  have e : (gate k b - 6201) / 2 = k.val := by cases b <;> simp [gate]; omega
  have f : decide ((gate k b - 6201) % 2 = 1) = b := by
    cases b <;> simp [gate]; omega
  rw [val,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),e,f]

private theorem vGt (d : Bool) (i : Fin 6) (s t : Endpt) :
    g.val rs (gtCode d i s t) ↔ truth (fun _ => false) p g.witness (gtCode d i s t) := by
  rw [val,ite_eq_left]
  unfold gtCode
  split
  · omega
  · split <;> first | exact Or.inl (small_flag ..) | omega

private theorem vTerm (pat : Fin 6 → Fin 6 → ProfileACanonical.ArcSign)
    (i : Fin 6) (s t : Mask) (rev : Bool) (k : Fin 7) :
    g.val rs (termCode pat i s t rev k) ↔
      truth (fun _ => false) p g.witness (termCode pat i s t rev k) := by
  simp only [termCode]
  split_ifs <;> first | exact g.vGt rs .. | rfl

private theorem sat_trivial (v : Atom → Prop) : satisfied v trivialClause := by
  classical
  simp [satisfied,trivialClause,model,pos,neg,em]

private theorem sat_cons (v : Atom → Prop) (l : Lit) (c : Clause) :
    satisfied v (l::c) ↔ model v l ∨ satisfied v c := by
  simp [satisfied]

private theorem sat_map {α : Type} (v : Atom → Prop) (f : α → Lit) (xs : List α) :
    satisfied v (xs.map f) ↔ ∃ x ∈ xs, model v (f x) := by simp [satisfied]

private theorem sat_nil (v : Atom → Prop) : ¬satisfied v [] := by simp [satisfied]

private theorem eval_pos (v : Atom → Prop) (a : Atom) : model v (pos a) ↔ v a := Iff.rfl
private theorem eval_neg (v : Atom → Prop) (a : Atom) : model v (neg a) ↔ ¬v a := Iff.rfl

private theorem common_ok (hp : Good p) (r : ProfileAUVWClauses.Rule) (ok : permitted r = true) :
    satisfied (g.atom rs) (input .facet r) := by
  classical
  cases r with
  | sign s i =>
    simp [input,clause,sat_cons,sat_nil,eval_neg,g.vFlag rs hp]
    exact le_total _ _
  | physicalPos s i =>
    by_cases hi : resident s i = true
    · simp only [input,clause,hi,ite_true,sat_cons,sat_nil,or_false,eval_neg,eval_pos,vPhysical,g.vFlag rs hp]
      exact or_iff_not_imp_left.mpr (fun a => (Classical.not_not.mp a : physical p s) i hi)
    · simpa [input,clause,hi] using sat_trivial (g.atom rs)
  | physicalIff s =>
    simp only [input,clause,sat_cons,sat_map,eval_pos,eval_neg,vPhysical,g.vFlag rs hp,ite_true,mem_residents]
    by_cases ph : physical p s
    · exact Or.inl ph
    · unfold physical at ph
      push Not at ph
      obtain ⟨i,hi,hn⟩ := ph
      exact Or.inr ⟨i,hi,not_lt.mpr hn⟩
  | full => simpa [input,clause,sat_cons,sat_nil,eval_pos,vPhysical] using full_physical p hp
  | invader s t =>
    by_cases test : (s != t && isSub s t) = true
    · obtain ⟨ne,sub⟩ := Bool.and_eq_true_iff.mp test
      have proper : maskFace s.val ⊂ maskFace t.val := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨(isSub_iff s t).mp sub,fun e => (bne_iff_ne.mp ne) (ProfileAStateSupport.maskFace_injective e)⟩
      simp only [input,clause,test,ite_true,sat_cons,sat_map,eval_neg,eval_pos,List.mem_filter,mem_residents,
        Bool.not_eq_true',vPhysical,g.vFlag rs hp]
      by_cases ph : physical p t
      · exact Or.inr (Or.inr (by
          obtain ⟨i,ht,hs,hit⟩ := nested_gain p hp s t proper ph
          exact ⟨i,⟨ht,hs⟩,hit⟩))
      · exact Or.inr (Or.inl ph)
    · simpa only [input,clause,test,Bool.false_eq_true,ite_false] using sat_trivial (g.atom rs)
  | activeNonempty =>
    exact (sat_map ..).mpr ⟨g.source,mem_faces.mpr (g.bounded _ (g.ends _ _ g.picked).1),
      (g.vActive rs _).mpr (g.ends _ _ g.picked).1⟩
  | activePhysical s =>
    simp only [input,clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos,vActive,vPhysical]
    exact (em (g.active s)).elim (fun a => Or.inr (g.realized s a)) Or.inl
  | next s dir =>
    simp only [input,clause,sat_cons,eval_neg,sat_map,eval_pos,List.mem_filter,mem_faces,bne_iff_ne,
      vActive]
    by_cases a : g.active s
    · right
      cases dir with
      | true =>
        obtain ⟨t,e⟩ := g.outgoing s a
        exact ⟨t,⟨g.bounded t (g.ends _ _ e).2.1,Ne.symm (g.ends _ _ e).2.2⟩,(g.vEdge rs ..).mpr e⟩
      | false =>
        obtain ⟨t,e⟩ := g.incoming s a
        exact ⟨t,⟨g.bounded t (g.ends _ _ e).1,(g.ends _ _ e).2.2⟩,(g.vEdge rs ..).mpr e⟩
    · exact Or.inl a
  | endpoint s t src =>
    cases src <;> simp only [input,clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos,
      Bool.false_eq_true,ite_false,ite_true,vEdge,vActive]
    all_goals
      by_cases e : g.edge s t
      · exact Or.inr (by first | exact (g.ends _ _ e).1 | exact (g.ends _ _ e).2.1)
      · exact Or.inl e
  | edgeSign s t i gain =>
    cases gain <;> simp only [input,clause,Bool.false_eq_true,ite_false,ite_true]
    all_goals split
    any_goals exact sat_trivial _
    all_goals
      rename_i hit
      obtain ⟨present,absent⟩ := Bool.and_eq_true_iff.mp hit
      simp only [Bool.not_eq_true'] at absent
      simp only [sat_cons,sat_nil,or_false,eval_neg,vEdge,g.vFlag rs hp,ite_true]
      by_cases e : g.edge s t
      · right
        first | exact not_lt_of_ge (g.gain s t e i present absent).le
              | exact not_lt_of_ge (g.loss s t e i present absent)
      · exact Or.inl e
  | _ => contradiction

private theorem opposite {f : Fin 7 → ℝ} (zero : ∑ j, f j = 0) (k : Fin 7) (hit : 0 < f k) :
    ∃ j, f j < 0 := by
  by_contra! no
  exact (Finset.sum_pos' (fun j _ => no j) ⟨k,Finset.mem_univ _,hit⟩).ne' zero

private theorem base_ok (hp : Good p) (arcs neg : Nat)
    (signs : ∀ i j, ProfileACanonical.RealizesSign (pattern arcs neg i j) (matrix p i j))
    (check : Check) (ok : usable rs (.base check) = true) :
    ∃ l ∈ CondensedFacetRules.literals arcs neg check, holds (g.val rs) l := by
  classical
  cases check with
  | common r =>
    obtain ⟨l,hl,hit⟩ := g.common_ok rs hp r ok
    exact ⟨_, List.mem_map.mpr ⟨l,hl,rfl⟩, hit⟩
  | asymm d i s t | between d i s t u | trans d i s t u =>
    simp [CondensedFacetRules.literals,AveragedFamilyClauses.literals,holds,vGt,truth_gt _ p hp g.witness]
    grind
  | row i s t on rev k =>
    have spec := term_spec (pattern arcs neg)
      (by intro i j; unfold pattern; split <;> first | decide | split <;> decide)
      (fun _ => false) p hp signs g.witness i s t
    simp only [CondensedFacetRules.literals,List.mem_cons,exists_eq_or_imp]
    simp only [holds, Bool.false_eq_true, ite_false, vTerm]
    by_cases hit : truth (fun _ => false) p g.witness (termCode (pattern arcs neg) i s t rev k)
    · right
      have sign := (spec rev k).mp hit
      have sum := row_zero p hp s t i
      have witness : ∃ j, truth (fun _ => false) p g.witness (termCode (pattern arcs neg) i s t (!rev) j) := by
        cases rev
        · obtain ⟨j,hj⟩ := opposite sum k sign
          exact ⟨j,(spec true j).mpr hj⟩
        · have z : (∑ j, -valueAt p s t i j) = 0 := by rw [Finset.sum_neg_distrib,sum,neg_zero]
          obtain ⟨j,hj⟩ := opposite z k (neg_pos.mpr sign)
          exact ⟨j,(spec false j).mpr (neg_lt_zero.mp hj)⟩
      obtain ⟨j,hj⟩ := witness
      exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,(g.vTerm rs ..).mpr hj⟩
    · exact Or.inl hit

private theorem failing (hp : Good p) (r : Record)
    (bad : ¬ r.agrees (fun s i => 0 < coordAt p s i)) :
    ∃ l ∈ r.failures, holds (g.val rs) l := by
  classical
  unfold Record.agrees at bad
  push Not at bad
  obtain ⟨s,i,absent,bad⟩ := bad
  have ht := g.vFlag rs hp s i true
  simp only [ite_true] at ht
  have lift : ∀ l : Literal, l ∈
      (if r.high.testBit (64*i.val+s.val) then [((flag s i true).code,false)] else []) ++
      (if r.low.testBit (64*i.val+s.val) then [((flag s i true).code,true)] else []) →
      l ∈ r.failures := by
    intro l hl
    exact List.mem_flatMap.mpr ⟨s,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨i,mem_species _,by simpa only [absent,Bool.false_eq_true,ite_false] using hl⟩⟩
  by_cases h : r.high.testBit (64*i.val+s.val) = true → 0 < coordAt p s i
  · obtain ⟨l,hit⟩ := bad h
    exact ⟨_,lift ((flag s i true).code,true) (List.mem_append_right _ (by simp [l])),ht.mpr hit⟩
  · push Not at h
    exact ⟨_,lift ((flag s i true).code,false) (List.mem_append_left _ (by simp [h.1])),
      fun a => h.2.not_gt (ht.mp a)⟩

/-- One marked returning arrow, with both endpoints and *all* propagated
sign tests witnessed by a single record, including tests off this path. -/
theorem covered (hp : Good p) {arcs neg : Nat}
    (signs : ∀ i j, ProfileACanonical.RealizesSign (pattern arcs neg i j) (matrix p i j))
    (checked : Refuted arcs neg rs) :
    ∃ r ∈ rs, r.contains g.source ∧ r.contains g.target ∧ r.agrees (fun s i => 0 < coordAt p s i) := by
  classical
  by_contra missing
  apply checked (g.val rs)
  refine ⟨by rw [val,ite_eq_left (by decide)]; exact truth_bottom _ p g.witness,?_⟩
  intro rule ok
  cases rule with
  | base c => exact g.base_ok rs hp arcs neg signs c ok
  | choose b =>
    have e := g.ends _ _ g.picked
    have a : g.active (g.side b) := by cases b; exact e.1; exact e.2.1
    exact ⟨_,List.mem_map.mpr ⟨_,mem_faces.mpr (g.bounded _ a),rfl⟩,(g.vSelect rs b _).mpr rfl⟩
  | pair s t =>
    by_cases a : s = g.source
    · by_cases b : t = g.target
      · subst s t
        have ne := (g.ends _ _ g.picked).2.2
        exact ⟨((Atom.edge g.source g.target).code,true),by simp [literals,ne],
          (g.vEdge rs ..).mpr g.picked⟩
      · exact ⟨(selector true t,false),by simp [literals],fun h => b ((g.vSelect rs true t).mp h)⟩
    · exact ⟨(selector false s,false),by simp [literals],fun h => a ((g.vSelect rs false s).mp h)⟩
  | shared s t =>
    exact ⟨((Atom.edge s t).code,false),by simp [literals],
      fun h => g.common s t ((g.vEdge rs s t).mp h) (eq_of_beq ok)⟩
  | gain s t i =>
    obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp ok
    by_cases e : g.edge s t
    · exact ⟨((flag s i true).code,true),by simp [literals],
        (g.vFlag rs hp s i true).mpr (g.gain s t e i ht (by simpa using hs))⟩
    · exact ⟨((Atom.edge s t).code,false),by simp [literals],fun h => e ((g.vEdge rs s t).mp h)⟩
  | mark k s b =>
    by_cases sel : s = g.side b
    · subst s
      exact ⟨(gate k b,true),by simp [literals],(g.vGate rs ..).mpr ok⟩
    · exact ⟨(selector b s,false),by simp [literals],fun h => sel ((g.vSelect rs b s).mp h)⟩
  | miss k =>
    have bound : k.val < rs.length := of_decide_eq_true ok
    let recd := rs[k.val]?.getD default
    have mem : recd ∈ rs := by simp only [recd,List.getElem?_eq_getElem bound,Option.getD_some]; exact List.getElem_mem ..
    by_cases a : recd.contains g.source
    · by_cases b : recd.contains g.target
      · obtain ⟨l,hl,h⟩ := g.failing rs hp recd (fun agr => missing ⟨recd,mem,a,b,agr⟩)
        exact ⟨l,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl),h⟩
      · exact ⟨(gate k true,false),by simp [literals],fun h => b ((g.vGate rs k true).mp h)⟩
    · exact ⟨(gate k false,false),by simp [literals],fun h => a ((g.vGate rs k false).mp h)⟩

end Circuit
end Maths.SixSpeciesClassification.CondensedReturns
