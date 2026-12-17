import Maths.SixSpeciesClassification.Hybrid.WallFace

/-! Acyclicity on supports visible behind finitely many walls implies
permanence. First obtain full ambient availability by trapping on every
visible feasible face. The top face then gives uniform persistence in
the absorbing box. There is no condition on a prefix or on blockers. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallPermanence
open Maths.Counterexample
open Set Filter Function Topology MeasureTheory
open scoped BoundedContinuousFunction
open ProfileARowCertificates ProfileAAmbientResidentCores ResidentMeanBridge
open ProfileACompactFlow (vectorField exists_ranked_absorbing_model)
open ProfileAFormalFaces (formalFace_unique_of_principal)
open RelayChain.Obstructions (Admissible Embeds)
open WallFamily (Domain Valid Allowed)
noncomputable section

section
variable (B : Interaction) (r U : State)
    (model : CompactBoxFlow.Model (vectorField B r) U)
    (good : Hybrid.Face → Prop) (W : Domain model good)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (acyclic : WallCore.Acyclic B r good)
    (hU : ∀ i, 0 < U i)
include principal acyclic hU W

/-- A weak hit at every initial state suffices to recover trapping on
the entire closed face. The wall domain was used only to prove the hit. -/
private theorem available_step (s : Fin 64) (contains : good (maskFace s.val))
    (available : ∀ a : Fin 64, good (maskFace a.val) →
      (maskFace a.val).card < (maskFace s.val).card → Available B r U model a) :
    Available B r U model s := by
  classical
  intro hs eligible
  let S := maskFace s.val
  have nonempty : S.Nonempty := (by decide : ∀ a : Fin 64, 0 < a.val → (maskFace a.val).Nonempty) s hs
  let : Nonempty S := nonempty.to_subtype
  let Y := ClosedFaceFlow.Space U S
  let F := ClosedFaceFlow.flow B r U model S
  let v := ClosedFaceFlow.populations U S
  let vr (i : S) := v i.val
  let g := rateFunction B r v
  let gr (i : S) := g i.val
  let p (_ : S) := (1:ℝ)
  let V := RealMonomialPersistence.value p vr
  let G : Y →ᵇ ℝ := ∑ i, p i • gr i
  have hp (i : S) : 0 < p i := zero_lt_one
  have nn (i : Fin 6) (x : Y) : 0 ≤ v i x := x.val.property.1 i
  have nr (i : S) := nn i.val
  have hF := ClosedFaceFlow.continuous_flow B r U model S
  have h0 := ClosedFaceFlow.flow_zero B r U model S
  have hadd := ClosedFaceFlow.flow_add B r U model S
  have ode (i : S) (x : Y) (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => vr i (F u x)) (vr i (F t x) * gr i (F t x)) t :=
    (facePhase B r U model S).ode i.val x t ht
  have hV := RealMonomialPersistence.continuous_value p hp vr
  have nonneg := RealMonomialPersistence.value_nonnegative p vr nr
  have initial (x : Y) (hx : 0 < V x) (i : S) : 0 < vr i x := by
    apply lt_of_le_of_ne (nr i x)
    intro eq
    exact hx.ne' ((RealMonomialPersistence.value_eq_zero_iff p hp vr nr x).mpr ⟨i,eq.symm⟩)
  have hG (x : Y) : G x = ∑ i, p i * gr i x := by simp [G]
  have evolve (t : ℝ) (ht : 0 ≤ t) (x : Y) :
      V (F t x) = V x * Real.exp (∫ u in (0:ℝ)..t, G (F u x)) := by
    simpa only [hG,V] using RealMonomialPersistence.evolution F hF h0 p vr gr nr ode t ht x
  obtain ⟨d,hd,persist⟩ := WallFace.eventual_weight B r U model good W S principal acyclic
    hU contains eligible.2 available
  have event (x : Y) (hx : 0 < V x) : ∀ᶠ t : ℝ in atTop, d ≤ V (F t x) := by
    have supp : ProfileAStateSupport.support U x.val = S := by
      ext i
      rw [ProfileAStateSupport.mem_support]
      refine ⟨fun pos => ?_,fun hi => initial x hx ⟨i,hi⟩⟩
      by_contra missing
      exact pos.ne' ((ClosedFaceFlow.zero_iff U S x.val).mp x.property i missing)
    filter_upwards [persist x.val supp,eventually_ge_atTop (0:ℝ)] with t hit ht
    change d ≤ WallFace.weight U S (ClosedFaceFlow.flow B r U model S t x).val
    rw [ClosedFaceFlow.flow_val B r U model S t ht]
    exact hit
  have iterate (n : ℕ) (x : Y) : (F 1)^[n] x = F (n:ℝ) x := by
    induction n with
    | zero => simpa using (h0 x).symm
    | succ n ih => rw [iterate_succ_apply',ih,Nat.cast_succ]; exact hadd 1 zero_le_one _ (Nat.cast_nonneg n) x
  have weak (x : Y) (hx : 0 < V x) : ∃ n : ℕ, d/2 < V ((F 1)^[n] x) := by
    obtain ⟨n,hn⟩ := (tendsto_natCast_atTop_atTop.eventually (event x hx)).exists
    exact ⟨n,iterate n x ▸ (half_lt_self hd).trans_le hn⟩
  let m := Real.exp (-‖G‖)
  have loss (x : Y) : m * V x ≤ V (F 1 x) := by
    rw [evolve 1 zero_le_one,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (nonneg x)
    apply Real.exp_le_exp.mpr
    simpa using BoundaryRepulsion.orbit_integral_lower F
      (fun x => hF.comp (continuous_id.prodMk continuous_const)) G x zero_le_one le_rfl
  obtain ⟨η,hη,N,hN,trap,entry⟩ := CompactPersistence.trapping_iterate_of_weak (F 1) V
    (hF.comp (continuous_const.prodMk continuous_id)) hV (half_pos hd) (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg G))) loss weak
  have step : (F 1)^[N] = F (N:ℝ) := funext (iterate N)
  rw [step] at trap entry
  obtain ⟨floor,hfloor,coords⟩ := RealMonomialPersistence.coordinates_of_value p hp vr nr hη
  apply ProfileAResidentFlowAttractor.exists_data_of_sample B r U model s.val hs eligible.1
  exact Classical.choice (ProfileAResidentAttractor.exists_data_of_trapping B r U hU model S
    (N:ℝ) (by exact_mod_cast hN) V hV η floor hfloor (fun x hx i hi => coords x hx ⟨i,hi⟩)
    trap (fun x hx => entry x (RealMonomialPersistence.value_positive p vr x (fun i => hx i i.property))))

/-- All ambient resident patches needed by the visible-set induction
are now available. The remaining faces play no role. -/
theorem available (s : Fin 64) (contains : good (maskFace s.val)) :
    Available B r U model s := by
  suffices h : ∀ n : ℕ, ∀ a : Fin 64, (maskFace a.val).card = n →
      good (maskFace a.val) → Available B r U model a from h _ s rfl contains
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a size inc
    exact available_step B r U model good W principal acyclic hU a inc
      (fun b hb smaller => ih _ (size ▸ smaller) b rfl hb)

/-- Coordinate bounds on the full compact box for all positive starts. -/
theorem uniform_lower (outer : feasible B r Finset.univ) (full : good Finset.univ) :
    ∃ d > (0:ℝ), ∀ z : CompactBoxFlow.Box U, (∀ i, 0 < z.val i) →
      ∀ᶠ t in atTop, ∀ i, d ≤ (model.flow t z).val i := by
  let S : Hybrid.Face := Finset.univ
  let : Nonempty S := Finset.univ_nonempty.to_subtype
  obtain ⟨η,hη,event⟩ := WallFace.eventual_weight B r U model good W S principal acyclic hU
    full outer (fun a ok _ => available B r U model good W principal acyclic hU a ok)
  obtain ⟨d,hd,coords⟩ := RealMonomialPersistence.coordinates_of_value (fun _ : S => 1)
    (fun _ => zero_lt_one) (fun i => ProfileACompactFlow.populations U i.val)
    (fun i => ProfileACompactFlow.populations_nonnegative U i.val) hη
  refine ⟨d,hd,fun z pos => ?_⟩
  have supp : ProfileAStateSupport.support U z = S := by
    ext i
    simp only [S,ProfileAStateSupport.mem_support,pos i,Finset.mem_univ]
  filter_upwards [event z supp] with t hit i
  exact coords _ hit ⟨i,Finset.mem_univ i⟩

end

/-- A criterion for any forward invariant closed domain admitting the
visible strata, independent of how the domain is constructed. -/
theorem permanent_of_domain {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    (good : Hybrid.Face → Prop) (full : good Finset.univ)
    (domains : ∀ U : State, (∀ i, 0 < U i) →
      ∀ model : CompactBoxFlow.Model (vectorField B r) U, Nonempty (Domain model good))
    (acyclic : WallCore.Acyclic B r good) :
    Maths.LotkaVolterra.Permanent B r := by
  have principal := principal_of_admissible hn ha
  obtain ⟨q,hq,hzero⟩ := eq
  have unique := formalFace_unique_of_principal B r principal Finset.univ q
    (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => hzero i)
  have outer : feasible B r Finset.univ := by
    intro i _
    rw [← unique]
    exact hq i
  obtain ⟨rank,hrank⟩ := positive_rank_of_admissible hn ha
  obtain ⟨U,hU,model,absorb⟩ := exists_ranked_absorbing_model B r rank hrank hn
  obtain ⟨W⟩ := domains U hU model
  obtain ⟨d,hd,uniform⟩ := uniform_lower B r U model good W principal acyclic hU outer full
  refine ⟨(admissible_global_bounds hn ha r).1, ?_⟩
  let hi := max (d+1) (Finset.univ.sup' Finset.univ_nonempty U)
  refine ⟨d,hi,hd,lt_of_lt_of_le (by linarith : d < d+1) (le_max_left _ _),
    fun x init sol => ?_⟩
  obtain ⟨a,_,z,hz,tail⟩ := absorb x init sol
  obtain ⟨L,hL⟩ := eventually_atTop.mp (uniform z hz)
  apply eventually_atTop.mpr
  refine ⟨a+max L 0, fun t ht i => ?_⟩
  have near := hL (t-a) (by linarith [le_max_left L 0])
  have id := tail (t-a) (by linarith [le_max_right L 0])
  rw [add_sub_cancel] at id
  rw [id]
  exact ⟨near i, ((model.flow (t-a) z).property.2 i).trans
    ((Finset.le_sup' U (Finset.mem_univ i)).trans (le_max_right _ _))⟩

/-- The active graph needs only visible supports, with no restriction
on the signs of other nonresident growth rates. -/
theorem permanent_of_not_marked {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    {α : Type*} [Finite α] {h : α → State} {i : α → Species}
    (valid : Valid B r h i)
    (none : ¬ Marked (fun S => feasible B r S ∧ Allowed h i S) (rate B r) ∅) :
    Maths.LotkaVolterra.Permanent B r := by
  apply permanent_of_domain hn ha r eq (Allowed h i) (WallFamily.allowed_full h i)
    (fun _ _ model => WallFamily.exists_domain model valid)
  intro cycle
  apply none
  refine marked_of_cycle _ _ ?_ cycle
  intro S T source target sub
  exact subface_invader_of_principal B r (principal_of_admissible hn ha) S T
    source.1 target.1 sub

/-- Sign-pattern version. The finite family can depend on both the matrix
and the growth vector, including all ties among its determinants. -/
theorem qualitative_of_not_marked {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn))
    (exclude : ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
      ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
        ∃ α : Type, Finite α ∧ ∃ (h : α → State) (i : α → Species),
          Valid B r h i ∧ ¬ Marked (fun S => feasible B r S ∧ Allowed h i S) (rate B r) ∅) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  intro B signs r eq
  have hb j := (signs j j).1.mpr (hn j)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  obtain ⟨α,finite,h,i,valid,none⟩ := exclude B signs r eq
  exact permanent_of_not_marked hb adm r eq valid none

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``available_step, ``available, ``uniform_lower, ``permanent_of_domain, ``permanent_of_not_marked, ``qualitative_of_not_marked] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallPermanence
