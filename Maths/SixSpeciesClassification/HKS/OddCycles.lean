import Maths.SixSpeciesClassification.Hosts.CycleHostPerturbation
import Maths.SixSpeciesClassification.ClassificationObligations
import Maths.SixSpeciesClassification.HKS.Words
import Maths.SixSpeciesClassification.NecessaryFeedback
import Maths.SixSpeciesClassification.Relabeling
import Maths.Counterexample.Permanence
import Maths.SixSpeciesClassification.HKS.Packet1
import Maths.SixSpeciesClassification.HKS.Packet2
import Maths.SixSpeciesClassification.HKS.Packet3
import Maths.SixSpeciesClassification.HKS.Packet4
import Maths.SixSpeciesClassification.HKS.Packet5
import Maths.SixSpeciesClassification.HKS.Packet6
import Maths.SixSpeciesClassification.HKS.Packet7
import Maths.SixSpeciesClassification.HKS.Packet8
import Maths.SixSpeciesClassification.HKS.Packet9
import Maths.SixSpeciesClassification.HKS.Packet10

/-! The odd-negative part of HKS cycle necessity (Theorem 2.3, condition C2).

The ten packets cover every signed simple cycle on at most six species with
an odd number q ≥ 3 of negative edges, up to rotation. Each packet's only
nonzero off-diagonal entries are that cycle's edges. In each fixed direction
of added interactions, all sufficiently small positive perturbations give
non-permanence with growth rates adjusted to retain the positive equilibrium.
Thus every host containing that cycle fails qualitative permanence. Together with
`cycle_product_nonpos_of_qualitative` (even numbers of negative edges), this
gives cycle necessity after the packet lookup and relabeling. -/
namespace Maths.SixSpeciesClassification.HKS
open Maths.Counterexample Maths.SixSpeciesClassification PerturbedBox
open Maths.LotkaVolterraRelayReduction CertifiedCycle
open CycleHosts (coefficients intrinsicRates cycle_perturbed_failure)
open RelayChain.Obstructions (Admissible)
open Set Filter Topology
noncomputable section

def OddCycle.packet : OddCycle → Packet 6 5 3
  | .c1 => Packet1.cycle | .c2 => Packet2.cycle | .c3 => Packet3.cycle
  | .c4 => Packet4.cycle | .c5 => Packet5.cycle | .c6 => Packet6.cycle
  | .c7 => Packet7.cycle | .c8 => Packet8.cycle | .c9 => Packet9.cycle
  | .c10 => Packet10.cycle

def OddCycle.geometry : OddCycle → Geometry 6 3
  | .c1 => Packet1.geometry | .c2 => Packet2.geometry | .c3 => Packet3.geometry
  | .c4 => Packet4.geometry | .c5 => Packet5.geometry | .c6 => Packet6.geometry
  | .c7 => Packet7.geometry | .c8 => Packet8.geometry | .c9 => Packet9.geometry
  | .c10 => Packet10.geometry

def OddCycle.point : OddCycle → Fin 6 → ℚ
  | .c1 => Packet1.point | .c2 => Packet2.point | .c3 => Packet3.point
  | .c4 => Packet4.point | .c5 => Packet5.point | .c6 => Packet6.point
  | .c7 => Packet7.point | .c8 => Packet8.point | .c9 => Packet9.point
  | .c10 => Packet10.point

theorem conclusion : ∀ t : OddCycle, t.geometry.Conclusion t.packet
  | .c1 => Packet1.conclusion | .c2 => Packet2.conclusion | .c3 => Packet3.conclusion
  | .c4 => Packet4.conclusion | .c5 => Packet5.conclusion | .c6 => Packet6.conclusion
  | .c7 => Packet7.conclusion | .c8 => Packet8.conclusion | .c9 => Packet9.conclusion
  | .c10 => Packet10.conclusion

theorem geometry_valid : ∀ t : OddCycle, t.geometry.Valid t.packet
  | .c1 => Packet1.geometry_valid | .c2 => Packet2.geometry_valid
  | .c3 => Packet3.geometry_valid | .c4 => Packet4.geometry_valid
  | .c5 => Packet5.geometry_valid | .c6 => Packet6.geometry_valid
  | .c7 => Packet7.geometry_valid | .c8 => Packet8.geometry_valid
  | .c9 => Packet9.geometry_valid | .c10 => Packet10.geometry_valid

theorem caps_strict : ∀ t : OddCycle, ∀ i, (t.geometry.ambient t.packet).capRate i < 0
  | .c1 => Packet1.caps_strict | .c2 => Packet2.caps_strict | .c3 => Packet3.caps_strict
  | .c4 => Packet4.caps_strict | .c5 => Packet5.caps_strict | .c6 => Packet6.caps_strict
  | .c7 => Packet7.caps_strict | .c8 => Packet8.caps_strict | .c9 => Packet9.caps_strict
  | .c10 => Packet10.caps_strict

theorem data : ∀ t : OddCycle, (∀ i, t.packet.A i i < 0) ∧
    (∀ i, 0 < t.point i ∧ t.packet.r i + ∑ j, t.packet.A i j * t.point j = 0) ∧
    (∀ a, ∑ i, ((1 : ℕ) : ℚ) * (t.packet.r i + ∑ j, t.packet.A i j * t.packet.node a j) < 0)
  | .c1 => Packet1.data | .c2 => Packet2.data | .c3 => Packet3.data
  | .c4 => Packet4.data | .c5 => Packet5.data | .c6 => Packet6.data
  | .c7 => Packet7.data | .c8 => Packet8.data | .c9 => Packet9.data
  | .c10 => Packet10.data

/-- As `CycleHosts.perturbed_failure`, with unit weights. -/
theorem odd_perturbed_failure (t : OddCycle) (D : Interaction) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ¬ Maths.LotkaVolterra.Permanent (matrix (coefficients t.packet) D s)
      (intrinsicAt (intrinsicRates t.packet) (fun i => (t.point i : ℝ)) D s) :=
  cycle_perturbed_failure t.packet t.geometry (conclusion t) (geometry_valid t).1
    (caps_strict t) (fun _ => 1) (data t).2.2 D (fun i => (t.point i : ℝ))

/-- As the private `CycleHosts.aligned_failure`: any host keeping the signs of
the packet's nonzero entries fails the common definition. No admissibility
hypothesis is used. -/
theorem odd_cycle_failure (t : OddCycle) (H : Interaction)
    (keep : ∀ i j, (coefficients t.packet i j < 0 → H i j < 0) ∧
      (0 < coefficients t.packet i j → 0 < H i j)) :
    ¬ Maths.LotkaVolterra.QualitativelyPermanent H := by
  let A := coefficients t.packet
  let D := fun i j => if A i j = 0 then H i j else 0
  obtain ⟨s,bad,hs⟩ := ((odd_perturbed_failure t D).and
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  let q := fun i => (t.point i : ℝ)
  have eq := (data t).2.1
  intro permanent
  have positive (i) : 0 < q i := Rat.cast_pos.mpr (eq i).1
  apply bad (permanent _ _ _ ⟨q,positive,?_⟩)
  · intro i j
    change (matrix A D s i j < 0 ↔ H i j < 0) ∧ (0 < matrix A D s i j ↔ 0 < H i j)
    change ∀ i j, (A i j < 0 → H i j < 0) ∧ (0 < A i j → 0 < H i j) at keep
    rcases lt_trichotomy (A i j) 0 with hn | he | hp
    · simp [PerturbedBox.matrix,D,hn.ne,hn,(keep i j).1 hn,not_lt_of_gt hn,not_lt_of_gt ((keep i j).1 hn)]
    · simp [PerturbedBox.matrix,D,he,mul_neg_iff,hs,hs.not_gt]
    · simp [PerturbedBox.matrix,D,hp.ne',hp,(keep i j).2 hp,not_lt_of_gt hp,not_lt_of_gt ((keep i j).2 hp)]
  · intro i
    change rate A D (intrinsicRates t.packet) q s q i = 0
    simp only [rate_eq,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
    change (t.packet.r i : ℝ) + ∑ j, (t.packet.A i j : ℝ) * (t.point j : ℝ) = 0
    exact_mod_cast (eq i).2

end
end Maths.SixSpeciesClassification.HKS
