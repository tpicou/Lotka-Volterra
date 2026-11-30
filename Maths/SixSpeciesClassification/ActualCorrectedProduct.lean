import Maths.SixSpeciesClassification.CorrectedGrowth
import Maths.SixSpeciesClassification.CompactStrictDecay
import Maths.SixSpeciesClassification.RealMonomialPersistence

/-! Actual all-real LV paths, support preservation, and corrected products.
Resident logarithm exponents may be negative; their coordinates are required
positive on the compact resident tube. Outsider powers have positive exponents
and remain continuous at zero. -/

open Set Filter Function Topology MeasureTheory

namespace Maths.SixSpeciesClassification.ActualCorrectedProduct
open ProfileARealization PositiveEquilibriumNormalization ProfileAFormalFaces CorrectedGrowth
noncomputable section

def CompleteLV (B : Interaction) (r : State) (x : ℝ → State) : Prop :=
  ∀ i t, HasDerivAt (fun s => x s i) (x t i * growth B r (x t) i) t

theorem continuous_path (B : Interaction) (r : State) (x : ℝ → State)
    (ode : CompleteLV B r x) : Continuous x :=
  continuous_pi (fun i => continuous_iff_continuousAt.mpr (fun t => (ode i t).continuousAt))

theorem coordinate_zero_iff (B : Interaction) (r : State) (x : ℝ → State)
    (ode : CompleteLV B r x) (i : Fin 6) (a b : ℝ) : x a i = 0 ↔ x b i = 0 := by
  have between (u v : ℝ) (huv : u ≤ v) : x v i = 0 ↔ x u i = 0 := by
    let y := fun t => x (u+t) i
    let g := fun t => growth B r (x (u+t)) i
    have cy : Continuous y := by
      exact ((continuous_apply i).comp (continuous_path B r x ode)).comp
        (continuous_const.add continuous_id)
    have cg : Continuous g := by
      have hx := continuous_path B r x ode
      dsimp [g, growth]
      fun_prop
    have dy (t : ℝ) : HasDerivAt y (y t * g t) t := by
      simpa [y,g,Function.comp_def] using (ode i (u+t)).comp t ((hasDerivAt_id t).const_add u)
    have evolution := TerminalTrap.coordinate_evolution y g cy cg (sub_nonneg.mpr huv)
      (fun t _ => dy t)
    have identity : y (v-u) = x v i := by dsimp [y]; congr 1; ring
    rw [identity] at evolution
    rw [evolution]
    simp [y, Real.exp_ne_zero]
  rcases le_total a b with h | h
  · exact (between a b h).symm
  · exact between b a h

theorem coordinate_positive (B : Interaction) (r : State) (x : ℝ → State)
    (ode : CompleteLV B r x) (nonnegative : ∀ t i, 0 ≤ x t i)
    (i : Fin 6) (initial : 0 < x 0 i) (t : ℝ) : 0 < x t i := by
  apply lt_of_le_of_ne (nonnegative t i)
  intro hz
  exact initial.ne' ((coordinate_zero_iff B r x ode i t 0).mp hz.symm)

def population (B : Interaction) (I : Face) (i : Fin 6) (x : State) : ℝ :=
  x i * Real.exp (∑ j : I, residentCoefficient B I i j * Real.log (x j))

theorem population_positive (B : Interaction) (I : Face) (i : Fin 6) (x : State)
    (positive : 0 < x i) : 0 < population B I i x :=
  mul_pos positive (Real.exp_pos _)

theorem population_zero_iff (B : Interaction) (I : Face) (i : Fin 6) (x : State) :
    population B I i x = 0 ↔ x i = 0 := by
  simp [population, Real.exp_ne_zero]

theorem continuous_population {X : Type*} [TopologicalSpace X]
    (B : Interaction) (I : Face) (i : Fin 6) (v : X → State)
    (hv : Continuous v) (residents : ∀ z j, j ∈ I → 0 < v z j) :
    Continuous (fun z => population B I i (v z)) := by
  apply (continuous_apply i |>.comp hv).mul
  apply Real.continuous_exp.comp
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (((continuous_apply (j : Fin 6)).comp hv).log
    (fun z => (residents z j j.property).ne'))

theorem population_derivative (B : Interaction) (r : State) (I : Face)
    (x : ℝ → State) (ode : CompleteLV B r x)
    (residents : ∀ t j, j ∈ I → 0 < x t j) (i : Fin 6) (t : ℝ) :
    HasDerivAt (fun s => population B I i (x s))
      (population B I i (x t) * correctedRate B r I i (x t)) t := by
  have logs (j : I) : HasDerivAt (fun s => Real.log (x s j))
      (growth B r (x t) j) t := by
    convert (ode j t).log (residents t j j.property).ne' using 1
    field_simp [(residents t j j.property).ne']
  have sumderiv : HasDerivAt
      (fun s => ∑ j : I, residentCoefficient B I i j * Real.log (x s j))
      (∑ j : I, residentCoefficient B I i j * growth B r (x t) j) t :=
    HasDerivAt.fun_sum (fun j _ => (logs j).const_mul _)
  convert (ode i t).mul sumderiv.exp using 1 <;>
    first | rfl | (dsimp only [population, correctedRate]; ring)

def product {ι : Type*} [Fintype ι] (p : ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∏ i, (v i) ^ p i

theorem continuous_product {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (v : ι → X → ℝ)
    (hv : ∀ i, Continuous (v i)) : Continuous (fun x => product p (fun i => v i x)) :=
  continuous_finsetProd _ (fun i _ => (Real.continuous_rpow_const (hp i).le).comp (hv i))

theorem product_derivative {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (v g : ι → ℝ → ℝ)
    (positive : ∀ i t, 0 < v i t)
    (ode : ∀ i t, HasDerivAt (v i) (v i t * g i t) t) (t : ℝ) :
    HasDerivAt (fun s => product p (fun i => v i s))
      (product p (fun i => v i t) * (∑ i, p i * g i t)) t := by
  have identity (s : ℝ) : product p (fun i => v i s) =
      Real.exp (∑ i, p i * Real.log (v i s)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (positive i s)]
    congr 1
    ring
  have logs (i : ι) : HasDerivAt (fun s => Real.log (v i s)) (g i t) t := by
    convert (ode i t).log (positive i t).ne' using 1
    field_simp [(positive i t).ne']
  have ds : HasDerivAt (fun s => ∑ i, p i * Real.log (v i s))
      (∑ i, p i * g i t) t :=
    HasDerivAt.fun_sum (fun i _ => (logs i).const_mul (p i))
  simpa only [identity] using ds.exp

theorem no_complete_positive_path_of_positive_rate
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (V g : X → ℝ) (hV : Continuous V) (hg : Continuous g)
    (strict : ∀ x, 0 < V x → 0 < g x)
    (path : ℝ → X) (positive : ∀ t, 0 < V (path t))
    (ode : ∀ t, HasDerivAt (fun s => V (path s)) (V (path t) * g (path t)) t) :
    False := by
  apply CompactStrictDecay.no_complete_positive_path V (fun x => -g x) hV hg.neg
    (fun x hx => neg_neg_of_pos (strict x hx)) (fun t => path (-t))
    (fun t => positive (-t))
  intro t
  convert (ode (-t)).comp t ((hasDerivAt_id t).neg) using 1 <;> first | rfl | ring

end
end Maths.SixSpeciesClassification.ActualCorrectedProduct
