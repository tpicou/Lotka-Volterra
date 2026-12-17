import Maths.SixSpeciesClassification.Hosts.C1Matching

/-! A perturbation of C1 with matching incoming signs at the two copies
admits a synchronized realization even when magnitudes in the host differ. -/
namespace C1Hosts
open Maths.Counterexample Maths.SixSpeciesClassification MotifHosts RelayHosts Filter Topology
open Clone.M4 (projection)
noncomputable section

def signValue (v : ℝ) : ℝ := if v < 0 then -1 else if 0 < v then 1 else 0

def compatible (H : Interaction) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 3 → signValue (H 0 j) = signValue (H 3 j)

private def newEdge (H : Interaction) (i j : Fin 6) : ℝ :=
  if A i j = 0 then signValue (H i j) else 0

def syncDirection (H : Interaction) (i j : Fin 6) : ℝ :=
  if i = 0 ∧ j = 0 then -newEdge H 0 3 else
  if i = 3 ∧ j = 3 then -newEdge H 3 0 else newEdge H i j

def pick : Fin 5 → Fin 6 := ![2,4,5,0,1]

def quotientDirection (H : Interaction) (a b : Fin 5) :=
  Clone.weightedBlock projection (fun _ => 1) (syncDirection H) (pick a) b

private theorem fibers (i : Fin 6) : i = pick (projection i) ∨ i = 3 := by
  fin_cases i <;> decide +kernel

private theorem duplicate (H : Interaction) (agree : compatible H) (k : Fin 5) :
    Clone.weightedBlock projection (fun _ => 1) (syncDirection H) 3 k =
      Clone.weightedBlock projection (fun _ => 1) (syncDirection H) 0 k := by
  have az : (A 3 0 = 0 ∧ A 0 3 = 0) ∧ ∀ j, j ≠ 0 → j ≠ 3 → (A 0 j = 0 ↔ A 3 j = 0) := by
    unfold A
    exact_mod_cast (show (baseQ 3 0 = 0 ∧ baseQ 0 3 = 0) ∧ ∀ j, j ≠ 0 → j ≠ 3 →
        (baseQ 0 j = 0 ↔ baseQ 3 j = 0) by decide +kernel)
  have ext (j : Fin 6) (h0 : j ≠ 0) (h3 : j ≠ 3) :
      newEdge H 3 j = newEdge H 0 j := by
    simp only [newEdge, ← az.2 j h0 h3, agree j h0 h3]
  fin_cases k <;> simp [Clone.weightedBlock, Fin.sum_univ_succ, projection,
    syncDirection, ext 1 (by decide) (by decide), ext 2 (by decide) (by decide),
    ext 4 (by decide) (by decide), ext 5 (by decide) (by decide)]

theorem direction_block (H : Interaction) (agree : compatible H) (i : Fin 6) (k : Fin 5) :
    Clone.weightedBlock projection (fun _ => 1) (syncDirection H) i k =
      quotientDirection H (projection i) k := by
  rcases fibers i with hi | rfl
  · exact congrArg (fun j => Clone.weightedBlock projection (fun _ => 1) (syncDirection H) j k) hi
  · exact duplicate H agree k

theorem sync_signs (H : Interaction)
    (keep : ∀ i j, (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Maths.LotkaVolterra.SameSigns (PerturbedBox.matrix A (syncDirection H) s) H := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let f := fun s => PerturbedBox.matrix A (syncDirection H) s i j
  have cont : Continuous f := by dsimp [f,PerturbedBox.matrix]; fun_prop
  have zero : f 0 = A i j := by simp [f,PerturbedBox.matrix]
  rcases lt_trichotomy (A i j) 0 with neg | eq | pos
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (cont.continuousAt.eventually
      (gt_mem_nhds (zero.trans_lt neg)))] with s hs
    exact ⟨iff_of_true hs ((keep i j).1 neg), iff_of_false hs.not_gt ((keep i j).1 neg).not_gt⟩
  · have ne : i ≠ j := by
      rintro rfl
      have d : ∀ k : Fin 6, baseQ k k < 0 := by decide +kernel
      have neg : A i i < 0 := by unfold A; exact_mod_cast d i
      exact neg.ne eq
    have dd : syncDirection H i j = signValue (H i j) := by
      have off (k : Fin 6) : ¬ (i = k ∧ j = k) := fun h => ne (h.1.trans h.2.symm)
      simp [syncDirection,off,newEdge,eq]
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with s hs
    change 0 < s at hs
    rcases lt_trichotomy (H i j) 0 with h | h | h <;>
      simp [PerturbedBox.matrix,eq,dd,signValue,h,hs,lt_asymm]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (cont.continuousAt.eventually
      (lt_mem_nhds (zero.symm ▸ pos)))] with s hs
    exact ⟨iff_of_false hs.not_gt ((keep i j).2 pos).not_gt, iff_of_true hs ((keep i j).2 pos)⟩

def padded (D : Fin 5 → Fin 5 → ℝ) : Interaction :=
  Fin.lastCases (fun _ => 0) (fun i => Fin.lastCases 0 (D i))

def core (H : Interaction) (s : ℝ) (i j : Fin 5) :=
  coreMatrix parent i j + s * quotientDirection H i j

theorem base_block (i : Fin 6) (k : Fin 5) :
    Clone.weightedBlock projection (fun _ => 1) A i k = coreMatrix parent (projection i) k := by
  have q : ∀ (j : Fin 6) (a : Fin 5), Clone.weightedBlock projection (fun _ => 1) baseQ j a =
      (parent.interaction (projection j).castSucc a.castSucc : ℚ) := by decide +kernel
  have eq := congrArg (fun v : ℚ => (v : ℝ)) (q i k)
  simpa [Clone.weightedBlock,A,coreMatrix,Packet.A,Rat.cast_sum,apply_ite] using eq

theorem sync_block (H : Interaction) (agree : compatible H) (s : ℝ) (i : Fin 6) (k : Fin 5) :
    Clone.weightedBlock projection (fun _ => 1) (PerturbedBox.matrix A (syncDirection H) s) i k =
      core H s (projection i) k := by
  rw [core,← base_block,← direction_block H agree]
  unfold Clone.weightedBlock
  simp only [mul_one,PerturbedBox.matrix,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

end
end C1Hosts
