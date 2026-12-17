import Maths.SixSpeciesClassification.Hybrid.LastThreeSaturation

/-! Checked subsequences select exactly the retained prefix and
saturation clauses. The remaining model must keep the original weak
graph flags, and may overwrite neither the proper bit nor the two
auxiliary ranges once they have been supplied. -/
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

open ProfileAFormalFaces (formalFace_unique_of_principal)
open Coverage.Points (Key)

def sub : Clauses → Clauses → Bool
  | [], ys => ys.isEmpty
  | _ :: _, [] => true
  | x :: xs, y :: ys => if x == y then sub xs ys else sub xs (y :: ys)

theorem sub_sound {xs ys : Clauses} (checked : sub xs ys = true) (sat : All v xs) :
    All v ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact sat
    | cons => contradiction
  | cons x xs ih =>
    have tail : All v xs := fun c hc => sat c (List.mem_cons_of_mem _ hc)
    cases ys with
    | nil => intro c hc; contradiction
    | cons y ys =>
      rw [sub] at checked
      split at checked
      · rename_i eq
        obtain rfl := beq_iff_eq.mp eq
        intro c hc
        rcases List.mem_cons.mp hc with rfl | h
        · exact sat _ List.mem_cons_self
        · exact ih checked tail c h
      · exact ih checked tail

variable (d : Layout)

def freeSlot (n : Nat) : Bool :=
  n != d.proper && (decide (n < d.first) || decide (d.first + 192 ≤ n)) &&
    (decide (n < d.sat) || decide (d.sat + 198 ≤ n))

theorem free_sound {xs : Clauses}
    (checked : (xs.all fun c => c.all fun l => freeSlot d l.1) = true)
    (keep : ∀ n, Free d n → (u n ↔ v n)) (sat : All v xs) : All u xs := by
  intro c hc
  obtain ⟨⟨n,b⟩,hl,ok⟩ := sat c hc
  have h : freeSlot d n = true := List.all_eq_true.mp (List.all_eq_true.mp checked c hc) _ hl
  have free : Free d n := by
    simpa [freeSlot,Free,and_assoc] using h
  refine ⟨(n,b),hl,?_⟩
  cases b
  · exact fun hit => ok ((keep n free).mp hit)
  · exact (keep n free).mpr ok

/-- These six blocks omit the weak, gains, ordered and saturation
blocks. Connectivity and dynamic witnesses may use new auxiliary
variables while preserving the same graph and rate atoms. -/
def Remaining (k : Key) (rest : Clauses) : Prop :=
  ∀ (B : Interaction) (r : State) (a : Face → Prop) (w : Face → ℝ),
    (∀ i, B i i < 0) → WallOptional.Fits k B → PrincipalGrowth.PrincipalPositive 6 (-B) →
    (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
    Evidence B r a w →
    ∃ v, (∀ n < 60501, v n ↔ primary B r a w n) ∧ All v rest

theorem models_of_remaining {k : Key} {early weak gains initial finalRows rest : Clauses}
    (graph : ∀ {v}, Trace414.GraphRules v → All v weak)
    (strict : ∀ {v}, PortfolioPredecessor.Strict v → All v gains)
    (short : ((weak ++ gains).all fun c => c.all fun l => decide (l.1 < 60501)) = true)
    (prefix_ok : sub (ordered d) initial = true) (sat_ok : sub (saturation d) finalRows = true)
    (space : (rest.all fun c => c.all fun l => freeSlot d l.1) = true)
    (assemble : ∀ {v}, All v (weak ++ gains) → All v initial → All v finalRows →
      All v rest → All v early)
    (remaining : Remaining k rest) : Models k early := by
  intro B r diag fit pp eq bad
  have full : feasible B r Finset.univ := by
    obtain ⟨q,hq,zero⟩ := eq
    have unique := formalFace_unique_of_principal B r pp Finset.univ q
      (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => zero i)
    intro i _
    rw [← unique]
    exact hq i
  obtain ⟨a,w,e⟩ := witness bad
  obtain ⟨v,keep,hv⟩ := remaining B r a w diag fit pp eq e
  obtain ⟨u,ok,p,aux⟩ := extend_aux d ((primaries pp).of_agree keep)
  refine ⟨w,u,e.law,p.binds,assemble ?_ (sub_sound prefix_ok (ordered_sound d e p aux))
    (sub_sound sat_ok (saturation_sound d e p aux pp)) (free_sound d space ok hv)⟩
  exact preserve (fun n hn => (ok n (below_free d hn)).trans (keep n hn))
    (bounded_of_all short) (all_append (graph (primary_graph e pp full))
      (strict (primary_strict e pp)))

theorem split_all {xs ys : Clauses} (h : All v (xs ++ ys)) : All v xs ∧ All v ys :=
  ⟨fun c hc => h c (List.mem_append.mpr (Or.inl hc)),
   fun c hc => h c (List.mem_append.mpr (Or.inr hc))⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``sub_sound,``free_sound,``models_of_remaining,``split_all] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
