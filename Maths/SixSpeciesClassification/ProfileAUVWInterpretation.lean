import Maths.SixSpeciesClassification.ProfileAUVWClauses
import Maths.SixSpeciesClassification.ProfileAUVWSignTable

/-! Interpret the finite tests on complementary coordinates of the normalized
matrix. The graph and selection witnesses are allowed to depend on the test. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWInterpretation
open ProfileAUVWExclusion ProfileAUVWRealization ProfileAUVWGeometry ProfileAUVWMixtures
open ProfileAUVWSignEquation ProfileAUVWClauses ProfileAUVWRootChecks ProfileAUVWAtlas
open ProfileARowCertificates (maskFace)
noncomputable section

open ProfileAUVWSignedBasis ProfileAUVWPolynomial in
theorem realized_row (k : Relative) (A : PrincipalGrowth.Square 6)
    (hA : PrincipalGrowth.PrincipalPositive 6 (-A)) (hd : ∀ i, A i i = -1)
    (hs : ∀ i j, ProfileACanonical.RealizesSign (display k i j) (A i j))
    (r : Fin 6 → ℝ) (s : Mask) (row : Row) (ok : row.usable = true) :
    Realized (fun a : Slot => ProfileAUVWBasis.coord (-A) r (resident a.1) a.2) (row.entries k s) := by
  cases row with
  | single t i =>
    have ht : resident t i = false := by simpa [Row.usable] using ok
    simpa only [Row.entries,ProfileAUVWSignTable.coeff_checked k t i ht,col,slots] using
      slots_realized k A hA hd hs r s t i none
  | diff h =>
    simpa only [Row.entries,ProfileAUVWSignTable.diff_checked,col,slots] using
      slots_realized k A hA hd hs r s (ProfileAUVWSignTable.comparison h).1
        (ProfileAUVWSignTable.comparison h).2.2 (some (ProfileAUVWSignTable.comparison h).2.1)

structure Witness where
  active : Mask → Prop
  chosen : Mask → Prop
  marked : Fin 6 → Prop
  outer : Mask

def Edge (p : Parameters) (w : Witness) (s t : Mask) : Prop :=
  w.active s ∧ w.active t ∧ s ≠ t ∧
  (∀ i, resident t i = true → resident s i = false → 0 ≤ coordAt p s i) ∧
  (∀ i, resident s i = true → resident t i = false → coordAt p t i ≤ 0)

def interp (p : Parameters) (w : Witness) : Atom → Prop
  | .rate s i b => if b then 0 < coordAt p s i else coordAt p s i < 0
  | .physical s => physical p s
  | .active s => w.active s
  | .chosen s => w.chosen s
  | .edge s t => Edge p w s t
  | .loss s i => w.chosen s ∧ coordAt p s i < 0
  | .bad s i => w.chosen s ∧ ¬ 0 < coordAt p s i
  | .weak35 => w.chosen 35 ∧ 0 < coordAt p 35 2
  | .row i => w.marked i
  | .outer s => s = w.outer

def Fits (p : Parameters) (w : Witness) (r : Root) : Prop :=
  (∀ s, w.chosen s → s ∈ r.vertices) ∧
  (∀ i s, w.chosen s → s ∈ r.gains i → 0 < coordAt p s i) ∧
  (r.nonpositive35 = true → w.chosen 35 → coordAt p 35 2 ≤ 0)

structure Scenario (k : Relative) (q : Query) (p : Parameters) (w : Witness) : Prop where
  existsActive : q ≠ .subfaces → ∃ s, w.active s
  activeBound : ∀ s, w.active s → s.val < 63
  activePhysical : ∀ s, w.active s → physical p s
  outgoing : q ≠ .subfaces → ∀ s, w.active s → ∃ t, Edge p w s t
  incoming : q = .root → ∀ s, w.active s → ∃ t, Edge p w t s
  existsChosen : q ≠ .facet → ∃ s, w.chosen s
  chosenBound : ∀ s, w.chosen s → s.val < 63
  chosenValid : ∀ s, w.chosen s → if q = .subfaces then physical p s else w.active s
  compensate : q ≠ .facet → ∀ s i, w.chosen s → resident s i = false →
    (q = .subfaces → w.marked i) → 0 < coordAt p s i →
    ∃ t, w.chosen t ∧ resident t i = false ∧ coordAt p t i < 0
  hasOmitted : q = .facet → ∃ i, w.marked i
  omitted : q = .facet → ∀ s i, w.active s → w.marked i → resident s i = false
  outerValid : q = .subfaces → w.outer ≠ 0 ∧ w.outer.val < 63 ∧ physical p w.outer
  outerRows : q = .subfaces → ∀ i, resident w.outer i = true → w.marked i
  strictSub : q = .subfaces → ∀ s, w.chosen s → s ≠ w.outer ∧ isSub s w.outer = true
  outsideRoots : q = .root → ∀ r ∈ atlas k, ¬Fits p w r

@[simp] theorem mem_faces {s : Mask} : s ∈ faces ↔ s.val < 63 := by simp [faces]
@[simp] theorem mem_species (i : Fin 6) : i ∈ species := by simp [species]
@[simp] theorem mem_residents {s : Mask} {i : Fin 6} : i ∈ residents s ↔ resident s i = true := by
  simp [residents]

theorem isSub_iff (s t : Mask) : isSub s t = true ↔ maskFace s.val ⊆ maskFace t.val := by
  simp only [isSub,List.all_eq_true,mem_residents]
  exact forall_congr' (fun i => by simp only [present_iff])

@[simp] theorem interp_flag (p : Parameters) (hp : Positive p) (w : Witness)
    (s : Mask) (i : Fin 6) (b : Bool) : interp p w (flag s i b) ↔
    (if b then 0 < coordAt p s i else coordAt p s i < 0) := by
  cases b <;> simp [interp,flag,(sign_erase p hp s i).1,(sign_erase p hp s i).2]

private theorem sat_trivial (v : Atom → Prop) : satisfied v trivialClause := by
  classical
  simp [satisfied,trivialClause,model,pos,neg,em]

private theorem sat_cons (v : Atom → Prop) (l : Lit) (c : Clause) :
    satisfied v (l::c) ↔ model v l ∨ satisfied v c := by
  simp [satisfied]

private theorem sat_append (v : Atom → Prop) (a b : Clause) :
    satisfied v (a++b) ↔ satisfied v a ∨ satisfied v b := by
  simp [satisfied,or_and_right,exists_or]

private theorem sat_map {α : Type} (v : Atom → Prop) (f : α → Lit) (xs : List α) :
    satisfied v (xs.map f) ↔ ∃ x ∈ xs, model v (f x) := by simp [satisfied]

private theorem sat_nil (v : Atom → Prop) : ¬satisfied v [] := by simp [satisfied]

private theorem eval_pos (v : Atom → Prop) (a : Atom) : model v (pos a) ↔ v a := Iff.rfl
private theorem eval_neg (v : Atom → Prop) (a : Atom) : model v (neg a) ↔ ¬v a := Iff.rfl

theorem sat_equation (p : Parameters) (hp : Positive p) (w : Witness)
    (k : Relative) (s : Mask) (row : Row) (dir : Bool) (tr : Nat)
    (realized : Realized (fun a : Slot => coordAt p a.1 a.2) (row.entries k s)) :
    satisfied (interp p w) (rowClause k s row dir tr) := by
  let z := fun a : Slot => coordAt p a.1 a.2
  let oriented := if dir then row.entries k s else (row.entries k s).map Term.reverse
  have h : Realized z oriented := by
    unfold oriented
    split <;> first | exact realized | exact realized.reverse
  have spec (f : ProfileAUVWSignEquation.Flag Slot) : interp p w (flag f.1.1 f.1.2 f.2) ↔ holds z f :=
    interp_flag p hp w _ _ _
  change satisfied _ (match (oriented.flatMap forcedOpposite).find?
      (fun f => (flag f.1.1 f.1.2 f.2).code == tr) with
    | none => trivialClause | some l => neg (flag l.1.1 l.1.2 l.2) ::
        (oriented.flatMap possible).map (fun f => pos (flag f.1.1 f.1.2 f.2)))
  split
  · exact sat_trivial _
  next l eq =>
    rw [sat_cons,eval_neg,sat_map]
    by_cases hit : holds z l
    · obtain ⟨b,hb,good⟩ := h.implication l (List.mem_of_find?_eq_some eq) hit
      exact Or.inr ⟨b,hb,(spec b).mpr good⟩
    · exact Or.inl (fun hl => hit ((spec l).mp hl))

private theorem sat_failure (p : Parameters) (w : Witness) (r : Root)
    (bounded : ∀ s, w.chosen s → s.val < 63) (fails : ¬Fits p w r) :
    satisfied (interp p w) (failClause r) := by
  classical
  by_contra denied
  apply fails
  simp only [failClause,sat_append,sat_map,List.mem_filter,mem_faces,decide_eq_true_eq,
    eval_pos,not_or] at denied
  refine ⟨?_,?_,?_⟩
  · intro s hs
    by_contra absent
    exact denied.1.1 ⟨s,⟨bounded s hs,absent⟩,hs⟩
  · intro i s hs gain
    by_contra loss
    apply denied.1.2
    refine ⟨_,List.mem_flatMap.mpr ⟨i,mem_species i,List.mem_map.mpr ⟨s,?_,rfl⟩⟩,?_⟩
    · simp [bounded s hs,gain]
    · exact ⟨hs,loss⟩
  · intro weak chosen
    apply le_of_not_gt
    intro gain
    apply denied.2
    simp only [weak,ite_true,sat_cons,eval_pos,sat_nil,or_false]
    exact ⟨chosen,gain⟩

theorem laws (k : Relative) (q : Query) (p : Parameters) (hp : Positive p)
    (rows : ∀ s (row : Row), row.usable = true →
      Realized (fun a : Slot => coordAt p a.1 a.2) (row.entries k s))
    (w : Witness) (h : Scenario k q p w) : Laws k q (interp p w) := by
  classical
  intro r ok
  cases r with
  | sign s i =>
    simp [clause,sat_cons,sat_nil,eval_neg,interp_flag p hp]
    exact le_total _ _
  | physicalPos s i =>
    by_cases hi : resident s i = true
    · simp only [clause,hi,ite_true,sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp_flag p hp]
      exact or_iff_not_imp_left.mpr (fun a => (Classical.not_not.mp a : physical p s) i hi)
    · simpa [clause,hi] using sat_trivial (interp p w)
  | physicalIff s =>
    simp only [clause,sat_cons,sat_map,eval_pos,eval_neg,interp_flag p hp,ite_true,mem_residents]
    change physical p s ∨ _
    by_cases ph : physical p s
    · exact Or.inl ph
    · unfold physical at ph
      push Not at ph
      obtain ⟨i,hi,hn⟩ := ph
      exact Or.inr ⟨i,hi,not_lt.mpr hn⟩
  | full => simpa [clause,sat_cons,sat_nil,eval_pos,interp] using full_physical p hp
  | face13 =>
    simp only [clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp_flag p hp,ite_true]
    exact Or.inr (face13_gain p hp)
  | invader s t =>
    by_cases test : (s != t && isSub s t) = true
    · obtain ⟨ne,sub⟩ := Bool.and_eq_true_iff.mp test
      have proper : maskFace s.val ⊂ maskFace t.val := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨(isSub_iff s t).mp sub,fun e => (bne_iff_ne.mp ne) (ProfileAStateSupport.maskFace_injective e)⟩
      simp only [clause,test,ite_true,sat_cons,sat_map,eval_neg,eval_pos,List.mem_filter,mem_residents,
        Bool.not_eq_true',interp_flag p hp]
      by_cases ph : physical p t
      · exact Or.inr (Or.inr (by
          obtain ⟨i,ht,hs,hit⟩ := nested_gain p hp s t proper ph
          exact ⟨i,⟨ht,hs⟩,hit⟩))
      · exact Or.inr (Or.inl ph)
    · simpa only [clause,test,Bool.false_eq_true,ite_false] using sat_trivial (interp p w)
  | equation s row dir trigger =>
    by_cases test : row.usable = true
    · simpa only [clause,test,ite_true] using sat_equation p hp w k s row dir trigger (rows s row test)
    · simpa only [clause,test,Bool.false_eq_true,ite_false] using sat_trivial (interp p w)
  | activeNonempty =>
    obtain ⟨s,hs⟩ := h.existsActive (by simpa [ProfileAUVWClauses.allowed] using ok)
    exact (sat_map ..).mpr ⟨s,mem_faces.mpr (h.activeBound s hs),hs⟩
  | activePhysical s =>
    simp only [clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos]
    exact (em (w.active s)).elim (fun a => Or.inr (h.activePhysical s a)) Or.inl
  | next s dir =>
    simp only [clause,sat_cons,eval_neg,sat_map,eval_pos,List.mem_filter,mem_faces,bne_iff_ne]
    by_cases a : w.active s
    · right
      cases dir with
      | true =>
        obtain ⟨t,e⟩ := h.outgoing (by simpa [ProfileAUVWClauses.allowed] using ok) s a
        exact ⟨t,⟨h.activeBound t e.2.1,Ne.symm e.2.2.1⟩,e⟩
      | false =>
        obtain ⟨t,e⟩ := h.incoming (by cases q <;> simp_all [ProfileAUVWClauses.allowed]) s a
        exact ⟨t,⟨h.activeBound t e.1,e.2.2.1⟩,e⟩
    · exact Or.inl a
  | endpoint s t src =>
    simp only [clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos]
    by_cases e : Edge p w s t
    · right
      cases src <;> first | exact e.1 | exact e.2.1
    · exact Or.inl e
  | edgeSign s t i gain =>
    cases gain <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true]
    all_goals split
    any_goals exact sat_trivial _
    all_goals
      rename_i hit
      obtain ⟨present,absent⟩ := Bool.and_eq_true_iff.mp hit
      simp only [Bool.not_eq_true'] at absent
      simp only [sat_cons,sat_nil,or_false,eval_neg,interp_flag p hp,ite_true]
      by_cases e : Edge p w s t
      · right
        first | exact not_lt_of_ge (e.2.2.2.1 i present absent) | exact not_lt_of_ge (e.2.2.2.2 i present absent)
      · exact Or.inl e
  | choose =>
    obtain ⟨s,hs⟩ := h.existsChosen (by simpa [ProfileAUVWClauses.allowed] using ok)
    exact (sat_map ..).mpr ⟨s,mem_faces.mpr (h.chosenBound s hs),hs⟩
  | chosenValid s =>
    simp only [clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos]
    by_cases a : w.chosen s
    · right
      have hit := h.chosenValid s a
      split <;> simp_all [interp]
    · exact Or.inl a
  | lossWitness s i mem =>
    cases mem <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true,sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp_flag p hp] <;> simp only [interp] <;> tauto
  | compensation s i =>
    have ok' : q ≠ .facet ∧ resident s i = false := by simpa [ProfileAUVWClauses.allowed] using ok
    simp only [clause,sat_append,sat_cons,sat_nil,or_false,eval_neg,eval_pos,sat_map,
      List.mem_filter,mem_faces,Bool.not_eq_true',interp_flag p hp,ite_true]
    by_cases a : w.chosen s
    · by_cases gain : 0 < coordAt p s i
      · by_cases mark : q = .subfaces → w.marked i
        · obtain ⟨t,chosen,absent,loss⟩ := h.compensate ok'.1 s i a ok'.2 mark gain
          exact Or.inr ⟨t,⟨h.chosenBound t chosen,absent⟩,chosen,loss⟩
        · push Not at mark
          left; left
          simp [mark.1,sat_cons,sat_nil,eval_neg,interp,mark.2]
      · exact Or.inl (Or.inr (Or.inr gain))
    · exact Or.inl (Or.inr (Or.inl a))
  | «omit» =>
    obtain ⟨i,hi⟩ := h.hasOmitted (by simpa [ProfileAUVWClauses.allowed] using ok)
    exact (sat_map ..).mpr ⟨i,mem_species _,hi⟩
  | facet i s =>
    simp only [clause]
    split
    next hi =>
      simp only [sat_cons,sat_nil,or_false,eval_neg]
      by_cases hm : w.marked i
      · exact Or.inr (fun ha => by simpa [hi] using h.omitted (by simpa [ProfileAUVWClauses.allowed] using ok) s i ha hm)
      · exact Or.inl hm
    · exact sat_trivial _
  | outerChoice =>
    obtain ⟨nz,proper,_⟩ := h.outerValid (by simpa [ProfileAUVWClauses.allowed] using ok)
    exact (sat_map ..).mpr ⟨w.outer,List.mem_filter.mpr ⟨mem_faces.mpr proper,bne_iff_ne.mpr nz⟩,rfl⟩
  | outerPhysical t =>
    simp only [clause,sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp]
    by_cases eq : t = w.outer
    · exact Or.inr (eq ▸ (h.outerValid (by simpa [ProfileAUVWClauses.allowed] using ok)).2.2)
    · exact Or.inl eq
  | outerRow t i =>
    simp only [clause]
    split
    next hi =>
      simp only [sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp]
      by_cases eq : t = w.outer
      · exact Or.inr (h.outerRows (by simpa [ProfileAUVWClauses.allowed] using ok) i (eq ▸ hi))
      · exact Or.inl eq
    · exact sat_trivial _
  | outside t s =>
    simp only [clause]
    split
    next hit =>
      simp only [sat_cons,sat_nil,or_false,eval_neg,interp]
      by_cases eq : t = w.outer
      · subst t
        right
        intro a
        obtain ⟨ne,sub⟩ := h.strictSub (by simpa [ProfileAUVWClauses.allowed] using ok) s a
        simp [ne,sub] at hit
      · exact Or.inl eq
    · exact sat_trivial _
  | badGain s i mem =>
    cases mem <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true,sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp_flag p hp] <;> simp only [interp] <;> tauto
  | badWeak mem =>
    cases mem <;> simp only [clause,Bool.false_eq_true,ite_false,ite_true,sat_cons,sat_nil,or_false,eval_neg,eval_pos,interp_flag p hp] <;> simp only [interp] <;> tauto
  | outsideRoot n =>
    simp only [clause]
    split
    next r eq =>
      exact sat_failure p w r h.chosenBound (h.outsideRoots (by simpa [ProfileAUVWClauses.allowed] using ok)
        r (List.mem_of_getElem? eq))
    · exact sat_trivial _

end
end Maths.SixSpeciesClassification.ProfileAUVWInterpretation
