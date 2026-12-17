import Maths.SixSpeciesClassification.Hybrid.FourSuppression

/-! The only possible suppression circuit would have three eligible
species and a common intermediate. All three interactions into that
intermediate have the same sign. -/
namespace Maths.SixSpeciesClassification.Hybrid.Four
open Maths.Counterexample
open RelayChain.Obstructions (Admissible)

variable {B : Interaction} (hn : ∀ i, B i i < 0) (ha : Admissible (graph B hn))
include hn ha

theorem no_back {r : State} {D G : Face} (sub : G ⊆ D)
    {i j : Species} (gi : i ∈ G) (gj : j ∈ G) (ij : i ≠ j)
    (one : Suppresses B r D G i j) (other : Suppresses B r D G j i) : False := by
  rcases one with x | ⟨k,_,kg,cross,one⟩
  · rcases other with y | ⟨l,_,lg,both,_⟩
    · exact two hn ha ij x y
    · have il : i ≠ l := fun h => lg (h ▸ gi)
      have jl : j ≠ l := fun h => lg (h ▸ gj)
      have pos := three hn ha ij il jl x both.left both.right
      exact both.not_both pos.1 pos.2
  have ik : i ≠ k := fun h => kg (h ▸ gi)
  have jk : j ≠ k := fun h => kg (h ▸ gj)
  rcases other with y | ⟨l,_,lg,both,other⟩
  · have pos := three hn ha (Ne.symm ij) jk ik y cross.left cross.right
    exact cross.not_both pos.1 pos.2
  by_cases same : k = l
  · subst l
    exact pair_incompatible hn ha r (sub gi) (sub gj) ij ik jk one other
  have il : i ≠ l := fun h => lg (h ▸ gi)
  have jl : j ≠ l := fun h => lg (h ▸ gj)
  rcases cross with ⟨neg,pos⟩ | ⟨pos,neg⟩
  · have rest := four hn ha ik ij il (Ne.symm jk) same jl neg pos.ne' both.left both.right
    exact both.not_both rest.2.1 rest.2.2
  · have rest := four hn ha (Ne.symm jk) same (Ne.symm ik) jl (Ne.symm ij) (Ne.symm il)
      neg both.left both.right pos.ne'
    exact both.not_both rest.1 rest.2.1

private def Link (B : Interaction) (k i j : Species) : Prop :=
  B i j < 0 ∨ Cross (B i k) (B k j)

private theorem not_direct {i j l k : Species} (ij : i ≠ j) (il : i ≠ l) (ik : i ≠ k)
    (jl : j ≠ l) (jk : j ≠ k) (lk : l ≠ k)
    (next : Link B k j l) (last : Link B k l i) : 0 ≤ B i j := by
  apply le_of_not_gt
  intro neg
  rcases next with a | a <;> rcases last with b | b
  · exact a.not_gt (three hn ha ij il jl neg a.ne b.ne).1
  · exact a.not_gt (four hn ha ij il ik jl jk lk neg a.ne b.left b.right).1
  · exact b.not_gt (four hn ha ij ik il jk jl (Ne.symm lk) neg a.left a.right b.ne).2.2
  · have pos := three hn ha ij ik jk neg a.left b.right
    have kl := (Or.resolve_left a (fun h => h.1.not_gt pos.1)).2
    have lk' := (Or.resolve_right b (fun h => h.2.not_gt pos.2)).1
    exact two hn ha lk lk' kl

/-- Only the orientations needed at one blocker are recorded. -/
def Hub (B : Interaction) (i j l k : Species) : Prop :=
  (B i k < 0 ∧ B j k < 0 ∧ 0 < B k i ∧ 0 < B k j ∧ 0 < B k l) ∨
  (0 < B i k ∧ 0 < B j k ∧ B k i < 0 ∧ B k j < 0 ∧ B k l < 0)

private theorem aligned {i j l k : Species} (ik : i ≠ k) (jk : j ≠ k) (lk : l ≠ k)
    (a : Cross (B i k) (B k j)) (b : Cross (B j k) (B k l))
    (c : Cross (B l k) (B k i)) : Hub B i j l k := by
  rcases a with ⟨neg,pos⟩ | ⟨pos,neg⟩
  · have lc := Or.resolve_right c (fun h => two hn ha ik neg h.2)
    have jb := Or.resolve_right b (fun h => two hn ha lk lc.1 h.2)
    exact Or.inl ⟨neg,jb.1,lc.2,pos,jb.2⟩
  · have jb := Or.resolve_left b (fun h => two hn ha jk h.1 neg)
    have lc := Or.resolve_left c (fun h => two hn ha lk h.1 jb.2)
    exact Or.inr ⟨pos,jb.1,lc.2,neg,jb.2⟩

/-- Pick the first eligible species in the positive topological order.
If every eligible species has a suppressor, its blocker must have
exactly the shape below. -/
theorem star {r : State} {D G : Face} (size : D.card ≤ 4) (sub : G ⊆ D)
    (ne : G.Nonempty) (next : ∀ i ∈ G, ∃ j ∈ G, i ≠ j ∧ Suppresses B r D G i j) :
    ∃ i j l k : Species, i ∈ D ∧ j ∈ D ∧ l ∈ D ∧ k ∈ D ∧
      i ≠ j ∧ i ≠ l ∧ i ≠ k ∧ j ≠ l ∧ j ≠ k ∧ l ≠ k ∧
      B i j = 0 ∧ B i l ≤ 0 ∧ 0 ≤ B j i ∧ 0 ≤ B j l ∧
      Hub B i j l k ∧ PairBlock B r D i j k := by
  obtain ⟨a,ga,source⟩ := negative_source hn ha G ne
  obtain ⟨b,gb,ab,edge⟩ := next a ga
  obtain ⟨k,dk,kg,_⟩ := Or.resolve_left edge (fun h => h.not_ge (source b gb ab))
  obtain ⟨rank,rising⟩ := positive_rank_of_admissible hn ha
  obtain ⟨i,gi,minimal⟩ := Finset.exists_min_image G rank ne
  obtain ⟨j,gj,ij,x⟩ := next i gi
  obtain ⟨l,gl,jl,y⟩ := next j gj
  have il : i ≠ l := by
    intro eq
    subst l
    exact no_back hn ha sub gi gj ij x y
  have ik : i ≠ k := fun h => kg (h ▸ gi)
  have jk : j ≠ k := fun h => kg (h ▸ gj)
  have lk : l ≠ k := fun h => kg (h ▸ gl)
  have casesD := four_set size (sub gi) (sub gj) (sub gl) dk ij il ik jl jk lk
  have only (u) (du : u ∈ D) (ug : u ∉ G) : u = k := by
    rcases casesD u du with h | h | h | h
    · exact (ug (h.symm ▸ gi)).elim
    · exact (ug (h.symm ▸ gj)).elim
    · exact (ug (h.symm ▸ gl)).elim
    · exact h
  obtain ⟨u,gu,lu,z⟩ := next l gl
  have ui : u = i := by
    rcases casesD u (sub gu) with h | h | h | h
    · exact h
    · subst u
      exact (no_back hn ha sub gj gl jl y z).elim
    · exact (lu h.symm).elim
    · exact (kg (h ▸ gu)).elim
  subst u
  have link {p q} (h : Suppresses B r D G p q) : Link B k p q := by
    rcases h with neg | ⟨w,hw,hg,cross,_⟩
    · exact Or.inl neg
    · rw [only w hw hg] at cross
      exact Or.inr cross
  have nij := not_direct hn ha ij il ik jl jk lk (link y) (link z)
  have njl := not_direct hn ha jl (Ne.symm ij) jk (Ne.symm il) lk ik (link z) (link x)
  have nli := not_direct hn ha (Ne.symm il) (Ne.symm jl) lk ij ik jk (link x) (link y)
  have nji : 0 ≤ B j i := le_of_not_gt fun neg => no_back hn ha sub gi gj ij x (Or.inl neg)
  have minj : B i j ≤ 0 := le_of_not_gt fun pos =>
    (minimal j gj).not_gt (rising i j (Ne.symm ij) pos)
  have minl : B i l ≤ 0 := le_of_not_gt fun pos =>
    (minimal l gl).not_gt (rising i l (Ne.symm il) pos)
  have orient := aligned hn ha ik jk lk (Or.resolve_left (link x) nij.not_gt)
    (Or.resolve_left (link y) njl.not_gt) (Or.resolve_left (link z) nli.not_gt)
  obtain ⟨w,hw,hg,_,block⟩ := Or.resolve_left x nij.not_gt
  rw [only w hw hg] at block
  exact ⟨i,j,l,k,sub gi,sub gj,sub gl,dk,ij,il,ik,jl,jk,lk,
    le_antisymm minj nij,minl,nji,njl,orient,block⟩

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  for decl in #[``no_back, ``star] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Four
