import Maths.SixSpeciesClassification.Hybrid.LastThreePrimaries

/-! Both directed trees exist inside the chosen component. Rank is
the number of faces at a strictly shorter distance. Six bits suffice
even though a chosen path may not be simple. -/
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

open PortfolioPredecessor (StrictStep)
open Relation

private def travel (R : Face → Face → Prop) (b : Face) : ℕ → Face → Prop
  | 0, S => S = b
  | n+1, S => ∃ T, travel R b n T ∧ R T S

private def depth (R : Face → Face → Prop) (b S : Face) : ℕ := by
  classical
  exact if h : ∃ n, travel R b n S then Nat.find h else 0

private theorem descending {R : Face → Face → Prop} {b S : Face}
    (path : ReflTransGen R b S) (diff : S ≠ b) :
    ∃ T, R T S ∧ depth R b T < depth R b S := by
  classical
  have arrive {U : Face} (p : ReflTransGen R b U) : ∃ n, travel R b n U := by
    induction p with
    | refl => exact ⟨0,rfl⟩
    | tail _ step ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,_,hn,step⟩
  have reach := arrive path
  have shortest : travel R b (depth R b S) S := by
    rw [depth,dite_eq_left reach]
    exact Nat.find_spec reach
  cases eq : depth R b S with
  | zero =>
    rw [eq] at shortest
    exact (diff shortest).elim
  | succ n =>
    rw [eq] at shortest
    obtain ⟨T,ht,edge⟩ := shortest
    refine ⟨T,edge,?_⟩
    have reachT : ∃ m, travel R b m T := ⟨n,ht⟩
    rw [depth,dite_eq_left reachT]
    exact Nat.lt_succ_of_le (Nat.find_min' reachT ht)

private def earlier (f : Face → ℕ) (S : Face) : Finset Mask :=
  Finset.univ.filter fun t => f (maskFace t.val) < f S

private theorem mem_earlier (f : Face → ℕ) (S : Face) (m : Mask) :
    m ∈ earlier f S ↔ f (maskFace m.val) < f S := by simp [earlier]

private def compress (f : Face → ℕ) (S : Face) : Fin 64 :=
  ⟨(earlier f S).card,by
    suffices (earlier f S).card < (Finset.univ : Finset Mask).card by
      simpa [Mask] using this
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,?_⟩
    intro back
    obtain ⟨m,eq⟩ := ProfileAStateSupport.maskFace_surjective S
    change maskFace m.val = S at eq
    have bad := (mem_earlier f S m).mp (back (Finset.mem_univ _))
    rw [eq] at bad
    exact lt_irrefl _ bad⟩

private theorem compress_lt {f : Face → ℕ} {S T : Face} (h : f T < f S) :
    compress f T < compress f S := by
  change (earlier f T).card < (earlier f S).card
  apply Finset.card_lt_card
  refine ⟨fun m hm => (mem_earlier f S m).mpr (((mem_earlier f T m).mp hm).trans h),?_⟩
  intro back
  obtain ⟨m,eq⟩ := ProfileAStateSupport.maskFace_surjective T
  change maskFace m.val = T at eq
  have hm : m ∈ earlier f S := (mem_earlier f S m).mpr (by rw [eq]; exact h)
  have bad := (mem_earlier f T m).mp (back hm)
  rw [eq] at bad
  exact lt_irrefl _ bad

def oriented (B : Interaction) (r : State) (a : Face → Prop) (rev : Bool)
    (S T : Face) : Prop :=
  if rev then StrictStep B r a T S else StrictStep B r a S T

def order (B : Interaction) (r : State) (a : Face → Prop) (b : Face) (rev : Bool) :
    Face → Fin 64 :=
  compress (depth (fun S T => oriented B r a rev T S) b)

theorem parent (e : Strong B r a) {b S : Face} (hb : a b) (hs : a S)
    (rev : Bool) (diff : S ≠ b) :
    ∃ T, oriented B r a rev S T ∧ order B r a b rev T < order B r a b rev S := by
  have walk : ReflTransGen (fun T U => oriented B r a rev U T) b S := by
    cases rev with
    | true => exact e.paths b hb S hs
    | false =>
      have reverse {T U : Face} (p : ReflTransGen (StrictStep B r a) T U) :
          ReflTransGen (fun V W => StrictStep B r a W V) U T := by
        induction p with
        | refl => exact .refl
        | tail _ step ih => exact ih.head step
      exact reverse (e.paths S hs b hb)
  obtain ⟨T,edge,lt⟩ := descending walk diff
  exact ⟨T,edge,compress_lt lt⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``descending,``compress_lt,``parent] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
