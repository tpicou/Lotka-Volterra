import Maths.SixSpeciesClassification.PerturbedBox
import Maths.SixSpeciesClassification.SchurNonpermanence

/-! Uniform inward and contraction estimates for the two perturbed Schur tubes.
The compact set includes points where a slow population is zero. -/
namespace SchurHosts
open Maths.SixSpeciesClassification SchurTrap SchurTube SchurCycle SchurNonpermanence
open Set Filter Topology
noncomputable section

abbrev TubePoint := SchurTrap.State × SchurTrap.State
def stateAt (e : ℝ) (p : TubePoint) := combine p.1 (resident e p.1 p.2)
def coordinates (e : ℝ) (z : FullState) : TubePoint := (slow z, errors e z)
theorem stateAt_coordinates (e : ℝ) (z : FullState) : stateAt e (coordinates e z) = z :=
  state_reconstruction e z

def K : Set TubePoint :=
  (Icc (0 : SchurTrap.State) (fun _ => 2) ×ˢ Icc (fun _ => -width) (fun _ => width)) ∩
  {p | 1/2 ≤ mass p.1 ∧ p.1 0 * p.1 1 * p.1 2 ≤ (mass p.1)^3/54}

theorem compact_K : IsCompact K := by
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  have hm : Continuous (fun p : TubePoint => mass p.1) := by unfold mass; fun_prop
  have hp : Continuous (fun p : TubePoint => p.1 0 * p.1 1 * p.1 2) := by fun_prop
  exact (isClosed_le (continuous_const (y:=(1/2:ℝ))) hm).inter
    (isClosed_le hp ((hm.pow 3).div_const 54))

def fast (z : FullState) : SchurTrap.State := ![z 3,z 4,z 5]
def displacement (D : Maths.Counterexample.Interaction) (q : FullState) (s : ℝ)
    (z : FullState) : FullState := fun i => s * ∑ j, D i j * (z j - q j)
def du (e : ℝ) (p : TubePoint) (c : FullState) :=
  velocity p.1 (perturb e p.2 + slow c)
def dw (e : ℝ) (p : TubePoint) (c : FullState) : SchurTrap.State :=
  fastVelocity (resident e p.1 p.2) p.2 + resident e p.1 p.2 * fast c

/-- At slot 2 we test the logarithmic contraction everywhere in the tube.
All other slots test the corresponding active wall. -/
def level (p : TubePoint) : Fin 9 → ℝ :=
  ![1/2-mass p.1, mass p.1-2, 0, p.2 0-width, -p.2 0-width,
    p.2 1-width, -p.2 1-width, p.2 2-width, -p.2 2-width]

def slope (e : ℝ) (p : TubePoint) (c : FullState) : Fin 9 → ℝ :=
  let u' := du e p c
  let E' := errorVelocity e u' (dw e p c)
  let logRate := mass (rates p.1 + (perturb e p.2 + slow c)) -
    3 * mass u' / max (1/2) (mass p.1)
  ![-mass u',mass u',logRate,E' 0,-E' 0,E' 1,-E' 1,E' 2,-E' 2]

def ceiling (i : Fin 9) : ℝ := if i = 2 then -(1/1600) else 0

private theorem base_inward {e : ℝ} (he : e = 1 ∨ e = -1) (p : TubePoint) (hk : p ∈ K)
    (i : Fin 9) (hw : level p i = 0) : slope e p 0 i < ceiling i := by
  have box (j) := And.intro (hk.1.1.1 j) (hk.1.1.2 j)
  have strip (j) := abs_le.mpr (And.intro (hk.1.2.1 j) (hk.1.2.2 j))
  have low := hk.2.1
  have pos : 0 < mass p.1 := lt_of_lt_of_le (by norm_num) low
  have share : shareProduct p.1 ≤ 1/54 := by
    apply (div_le_iff₀ (pow_pos pos 3)).mpr
    linarith [hk.2.2]
  have tol := (tube_bounds he p.1 p.2 box strip).2
  have M := mass_walls p.1 (perturb e p.2) (fun j => (box j).1) tol
  have V := fast_walls he p.1 p.2 box strip
  have L := robust_log_contraction p.1 (perturb e p.2) (fun j => (box j).1) low share tol
  have sz : slow 0 = 0 := by ext j; fin_cases j <;> rfl
  have fz : fast 0 = 0 := by ext j; fin_cases j <;> rfl
  simp only [slope,du,dw,sz,fz,add_zero,mul_zero,max_eq_right low]
  fin_cases i <;> norm_num [level,ceiling,sub_eq_zero] at hw ⊢
  · exact M.1 hw.symm
  · exact M.2 hw
  · change logSlope p.1 (perturb e p.2) < _
    linarith
  · exact (V 0).1 hw
  · exact (V 0).2 (by linarith)
  · exact (V 1).1 hw
  · exact (V 1).2 (by linarith)
  · exact (V 2).1 hw
  · exact (V 2).2 (by linarith)

theorem slope_log (e : ℝ) (p : TubePoint) (c : FullState) (h : 1/2 ≤ mass p.1) :
    slope e p c 2 = logSlope p.1 (perturb e p.2 + slow c) := by
  simp only [slope,Matrix.cons_val,du,logSlope,max_eq_right h]
  rfl

private theorem stateAt_cont (e : ℝ) : Continuous (stateAt e) := by
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [stateAt,combine,resident] <;> fun_prop

private theorem slope_cont (e : ℝ) (i : Fin 9) :
    Continuous (fun v : TubePoint × FullState => slope e v.1 v.2 i) := by
  fin_cases i <;>
    dsimp [slope,du,dw,velocity,fastVelocity,errorVelocity,perturb,slow,fast,resident,rates,mass] <;>
    fun_prop (disch := intro x; exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)).ne')

/-- A single perturbation size works on all closed walls and all slow
boundary faces, for any fixed choice of the added interaction coefficients. -/
theorem robust_tube {e : ℝ} (he : e = 1 ∨ e = -1) (D : Maths.Counterexample.Interaction)
    (q : FullState) : ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ K, ∀ i, level p i = 0 →
      slope e p (displacement D q s (stateAt e p)) i < ceiling i := by
  have cc : Continuous (fun v : ℝ × TubePoint => displacement D q v.1 (stateAt e v.2)) := by
    have cs := (stateAt_cont e).comp (continuous_snd (X:=ℝ))
    unfold displacement
    fun_prop
  have each (i : Fin 9) : ∀ᶠ s : ℝ in 𝓝 0, ∀ p ∈ K, level p i = 0 →
      slope e p (displacement D q s (stateAt e p)) i < ceiling i := by
    have cl : Continuous (fun p => level p i) := by fin_cases i <;> dsimp [level,mass] <;> fun_prop
    have comp := compact_K.inter_right (isClosed_eq cl (continuous_const (y:=(0:ℝ))))
    have near := PerturbedBox.uniform_open (p:=(0:ℝ)) comp
      (isOpen_lt ((slope_cont e i).comp (continuous_snd.prodMk cc)) (continuous_const (y:=ceiling i)))
      (fun p hp => by
        change slope e p (displacement D q 0 (stateAt e p)) i < _
        rw [show displacement D q 0 (stateAt e p) = 0 by ext j; simp [displacement]]
        exact base_inward he p hp.1 i hp.2)
    filter_upwards [near] with s hs p hp hi using hs p ⟨hp,hi⟩
  filter_upwards [eventually_all.mpr each] with s hs p hp i hi using hs i p hp hi

end
end SchurHosts
