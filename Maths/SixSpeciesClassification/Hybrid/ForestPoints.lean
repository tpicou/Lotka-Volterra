import Maths.SixSpeciesClassification.Hybrid.ExtraPointBridge
import Maths.LotkaVolterraObstructions.Forest
import Maths.LotkaVolterra.ForwardSolutions

/-! The remaining eight sign-test keys are trees with opposite signs on
each reciprocal pair. The ranked forest result allows one-way edges too.
The common box and the uniqueness conclusion give the shared contract. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.ForestPoints
open CondensedFacetRules (pattern)
open CondensedFacetTransport (Realizes)
open Points (Key PermanentKey)
open Filter

set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 2048

def keys : List Key :=
  [(0x5e8420820,0x440420800),(0x4ec410820,0x64400800),
   (0x662908420,0x600100420),(0x662908420,0x60900400),
   (0x14a528420,0x428420),(0x14a528420,0xa028020),
   (0x14a528420,0xa120020),(0x14a528420,0x14a008000)]

theorem distinct : keys.Nodup ∧ keys.length = 8 := by decide +kernel

def Check (k : Key) (rank : Fin 6 → ℕ) : Prop :=
  let s := pattern k.1 k.2
  (∀ i j, rank i = rank j → i = j) ∧
    (∀ i j, i ≠ j → s i j = 0 ∨ s j i = 0 ∨
      (s i j = 1 ∧ s j i = 2) ∨ (s i j = 2 ∧ s j i = 1)) ∧
    (∀ v i j, rank i < rank v → rank j < rank v →
      (s v i ≠ 0 ∨ s i v ≠ 0) → (s v j ≠ 0 ∨ s j v ≠ 0) → i = j)

/-- The second ordering follows the path starting at vertex 0. -/
def order (k : Key) : Fin 6 → ℕ :=
  if k.1 = 0x14a528420 then ![0,5,2,3,4,1] else ![5,4,3,2,1,0]

theorem checked : ∀ k ∈ keys, Check k (order k) := by
  intro k hk
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- Applies to every realization with this exact sign pattern.
No positive equilibrium, solution or weights are additional premises. -/
theorem permanent {k : Key} {rank : Fin 6 → ℕ}
    (ok : Check k rank) : PermanentKey k := by
  obtain ⟨inj,opposed,earlier⟩ := ok
  intro A hA B signs r eq
  obtain ⟨a,ha,heq⟩ := eq
  have hB : Realizes k.1 k.2 B := by
    intro i j
    refine ⟨fun hz => ?_,fun hp => (signs i j).2.mpr ((hA i j).2.1 hp),
      fun hn => (signs i j).1.mpr ((hA i j).2.2 hn)⟩
    have z := (hA i j).1 hz
    rcases lt_trichotomy (B i j) 0 with neg | zero | pos
    · exact False.elim (((signs i j).1.mp neg).ne z)
    · exact zero
    · exact False.elim (((signs i j).2.mp pos).ne' z)
  have opp (i j) (ne : i ≠ j) : B i j * B j i ≤ 0 := by
    rcases opposed i j ne with z | z | ⟨p,n⟩ | ⟨n,p⟩
    · simp [(hB i j).1 z]
    · simp [(hB j i).1 z]
    · exact mul_nonpos_of_nonneg_of_nonpos ((hB i j).2.1 p).le ((hB j i).2.2 n).le
    · exact mul_nonpos_of_nonpos_of_nonneg ((hB i j).2.2 n).le ((hB j i).2.1 p).le
  let e : Fin 6 ↪ ℕ := ⟨rank,fun {_ _} eq => inj _ _ eq⟩
  have nz {i j} (h : B i j ≠ 0) : pattern k.1 k.2 i j ≠ 0 :=
    fun zero => h ((hB i j).1 zero)
  have parent : ∀ v i j, e i < e v → e j < e v →
      (B v i ≠ 0 ∨ B i v ≠ 0) → (B v j ≠ 0 ∨ B j v ≠ 0) → i = j :=
    fun v i j hi hj x y => earlier v i j hi hj (x.imp nz nz) (y.imp nz nz)
  have trajectories := RelayChain.Forest.ranked_permanence B
    (CondensedFacetTransport.diagonal hB) opp e parent r a ha heq
  obtain ⟨l,u,hl,hu,box⟩ := Maths.LotkaVolterra.common_box
    (fun i => a i/2) (fun i => 2*a i) (fun i => half_pos (ha i))
  refine ⟨?_,l,u,hl,hu,?_⟩
  · intro z hz
    obtain ⟨x,h0,sol,pos,_⟩ := trajectories z hz
    exact ⟨x,h0,sol,pos⟩
  · intro y hy sol
    obtain ⟨x,h0,_,_,_,eventual,unique⟩ := trajectories (y 0) hy
    filter_upwards [eventually_ge_atTop (0:ℝ),eventual] with t ht bound i
    rw [unique y rfl sol ht]
    exact ⟨(box i).1.trans (bound i).1.le,(bound i).2.le.trans (box i).2⟩

theorem resolved : Extra.Resolves keys :=
  fun k member => permanent (checked k member)

open Lean Elab Command in
run_cmd do
  for decl in #[``distinct, ``checked, ``permanent, ``resolved] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axioms.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.ForestPoints
