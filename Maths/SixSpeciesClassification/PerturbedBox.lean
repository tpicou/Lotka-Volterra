import Maths.SixSpeciesClassification.Classification
import Maths.LotkaVolterra.ForwardSolutions

/-! Continuous finite-time dependence for interaction perturbations fixing a
prescribed equilibrium. The perturbation parameter is an additional
coordinate with zero derivative in a compact invariant box. -/
namespace Maths.SixSpeciesClassification.PerturbedBox
open Set Filter Topology Maths.Counterexample
noncomputable section

def matrix (A D : Interaction) (s : ℝ) : Interaction := fun i j => A i j + s * D i j
def intrinsicAt (r q : State) (D : Interaction) (s : ℝ) : State :=
  fun i => r i - s * ∑ j, D i j * q j
def rate (A D : Interaction) (r q : State) (s : ℝ) (x : State) (i : Fin 6) : ℝ :=
  perCapita (matrix A D s) (intrinsicAt r q D s) x i

theorem rate_eq (A D : Interaction) (r q : State) (s : ℝ) (x : State) (i : Fin 6) :
    rate A D r q s x i = perCapita A r x i + s * ∑ j, D i j * (x j - q j) := by
  simp only [rate,perCapita,matrix,intrinsicAt,add_mul,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← mul_assoc,← Finset.mul_sum]
  ring_nf
  simp only [mul_assoc,← Finset.mul_sum]
  ring

/-- A strict test on an entire compact set persists at every point of that
set throughout one neighborhood of the parameter. -/
theorem uniform_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {K : Set Y} (compact : IsCompact K) {O : Set (X × Y)} (op : IsOpen O)
    (base : ∀ y ∈ K, (p,y) ∈ O) : ∀ᶠ s in 𝓝 p, ∀ y ∈ K, (s,y) ∈ O := by
  obtain ⟨u,v,ou,_,inc,cover,sub⟩ := generalized_tube_lemma (isCompact_singleton (x := p))
    compact op (by rintro ⟨s,y⟩ ⟨rfl,hy⟩; exact base y hy)
  filter_upwards [ou.mem_nhds (inc (mem_singleton p))] with s hs y hy
  exact sub ⟨hs,cover hy⟩

abbrev Extended := Fin 6 ⊕ Unit
private def pack (s : ℝ) (x : State) : Extended → ℝ := Sum.elim x (fun _ => s)
private def fieldAt (A D : Interaction) (r q : State) (y : Extended → ℝ) : Extended → ℝ :=
  Sum.elim (fun i => y (.inl i) * rate A D r q (y (.inr ())) (fun j => y (.inl j)) i) (fun _ => 0)

structure Family (A D : Interaction) (r q U : State) where
  radius : ℝ
  radius_pos : 0 < radius
  flow : ℝ → ℝ → Orthant → Orthant
  continuous : Continuous fun p : ℝ × ℝ × Orthant => flow p.1 p.2.1 p.2.2
  agrees : ∀ {s : ℝ}, s ∈ Icc 0 radius → ∀ (z : Orthant), z.val ≤ U →
    ∀ (x : ℝ → State), x 0 = z.val → Solution (matrix A D s) (intrinsicAt r q D s) x →
    ∀ t ≥ 0, (flow s t z).val = x t

theorem family (A D : Interaction) (r q U : State) (pos : ∀ i, 0 < U i)
    (walls : ∀ x ∈ Icc 0 U, ∀ i, x i = U i → perCapita A r x i < 0) :
    Nonempty (Family A D r q U) := by
  let R := rate A D r q
  have good : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, ∀ x ∈ Icc 0 U, x i = U i → R s x i < 0 := by
    apply eventually_all.mpr
    intro i
    let K := Icc (0:State) U ∩ {x | x i = U i}
    have ck : IsCompact K := isCompact_Icc.inter_right (isClosed_eq (continuous_apply i) continuous_const)
    have cr : Continuous fun p : ℝ × State => R p.1 p.2 i := by
      dsimp [R,rate,intrinsicAt,matrix,perCapita]; fun_prop
    have localGood := uniform_open (p := (0:ℝ)) ck (isOpen_lt cr continuous_const)
      (fun x hx => by
        change rate A D r q 0 x i < 0
        simpa [rate_eq] using walls x hx.1 i hx.2)
    filter_upwards [localGood] with s hs x hx eq
    exact hs x ⟨hx,eq⟩
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp good
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  let upper := pack a U
  have hu : 0 ≤ upper := by
    rintro (i | i)
    · exact (pos i).le
    · exact ha.le
  let F := fieldAt A D r q
  have smooth : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    rintro (i | i)
    · dsimp [F,fieldAt,rate,perCapita,matrix,intrinsicAt]; fun_prop
    · exact contDiff_const
  obtain ⟨M⟩ := RelayChain.BoxFlow.exists_model F smooth upper hu (by
    intro z _ i zero
    cases i with
    | inl j => change z (.inl j) * _ = 0; rw [zero,zero_mul]
    | inr j => rfl) (by
    intro z hz i atTopWall
    cases i with
    | inr j => exact le_rfl
    | inl j =>
      have h0 : 0 ≤ z (.inr ()) := hz.1 _
      have h1 : z (.inr ()) ≤ a := hz.2 _
      have small : z (.inr ()) ∈ Metric.ball (0:ℝ) δ := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg h0]; dsimp [a] at h1; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hz.1 _) ((ball small) j (fun k => z (.inl k))
        ⟨fun k => hz.1 _,fun k => hz.2 _⟩ atTopWall).le)
  let input (s : ℝ) (z : Orthant) : RelayChain.BoxFlow.Box upper :=
    ⟨pack (max 0 (min s a)) (fun i => min (z.val i) (U i)), by
      constructor
      · rintro (i|i)
        · exact le_min (z.property _) (pos _).le
        · exact le_max_left ..
      · rintro (i|i)
        · exact min_le_right ..
        · exact max_le ha.le (min_le_right ..)⟩
  let output (y : RelayChain.BoxFlow.Box upper) : Orthant :=
    ⟨fun i => y.val (.inl i), fun i => y.property.1 _⟩
  have ci : Continuous fun p : ℝ × Orthant => input p.1 p.2 := by
    apply Continuous.subtype_mk
    apply continuous_pi
    rintro (i|i)
    · exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).min continuous_const)
    · exact continuous_const.max (continuous_fst.min continuous_const)
  have co : Continuous output := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  refine ⟨⟨a,ha,fun s t z => output (M.flow t (input s z)),?_,?_⟩⟩
  · exact co.comp (M.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (ci.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  · intro s hs z hz x x0 sol t ht
    let y := fun u => pack s (x u)
    have ode : RelayChain.BoxFlow.ForwardSolution F y := by
      intro u hu
      apply hasDerivAt_pi.mpr
      rintro (i|i)
      · exact sol u hu i
      · exact hasDerivAt_const _ _
    have start : y 0 = (input s z).val := by
      funext i
      cases i with
      | inl j => exact (congrFun x0 j).trans (min_eq_left (hz j)).symm
      | inr j => exact (by simp [y,input,pack,min_eq_left hs.2,max_eq_right hs.1])
    exact funext fun i => (congrFun (M.agrees y ode (input s z) start t ht) (.inl i)).symm

end
end Maths.SixSpeciesClassification.PerturbedBox
