import Maths.SixSpeciesClassification.Hybrid.WallPermanence

/-! Combining strict invasion prefixes with logarithmic walls. The prefix
is computed from every feasible support. Wall constraints apply only to
the active supports, leaving even an empty prefix blocker available.
The proof does not assume the prefix coordinates themselves are a face
with a positive equilibrium. -/
namespace Maths.SixSpeciesClassification.Hybrid.WallPrefix
open Maths.Counterexample
open Set Filter Function Topology
open ProfileACompactFlow (vectorField)
open ProfileAStateSupport (support mem_support)
open CompactBoxFlow (Box)
open RelayChain.Obstructions (Admissible Embeds)
open WallFamily (Domain Valid Allowed)
noncomputable section

variable {B : Interaction} {r U : State}
    {model : CompactBoxFlow.Model (vectorField B r) U}

/-- Intersection requires neither a common entrance time for all orbits
nor a uniform estimate on how long the transient can last. -/
def inter {P Q : Hybrid.Face → Prop} (D : Domain model P) (E : Domain model Q) :
    Domain model (fun S => P S ∧ Q S) where
  K := D.K ∩ E.K
  closed := D.closed.inter E.closed
  forward := by
    intro t ht z hz
    exact ⟨D.forward t ht hz.1,E.forward t ht hz.2⟩
  seen := fun z hz => ⟨D.seen z hz.1,E.seen z hz.2⟩
  entry := fun z vis => (D.entry z vis.1).and (E.entry z vis.2)

/-- Keep every state whose entire forward trajectory stays above the
uniform prefix product floor. The set is closed by intersection over time.
Eventual persistence of the product gives entrance for every state whose
support contains the prefix, whether or not other populations are present. -/
theorem prefix_domain (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (model : CompactBoxFlow.Model (vectorField B r) U) :
    Nonempty (Domain model (fun S => chosen B r ⊆ S)) := by
  let E := boxPhase B r U model
  obtain ⟨d,hd,event⟩ := E.eventual_product principal
  have cont : Continuous E.product :=
    RealMonomialPersistence.continuous_value (fun _ : chosen B r => 1)
      (fun _ => zero_lt_one) E.variablesOnPrefix
  let K := {z : Box U | ∀ t ≥ 0, d ≤ E.product (model.flow t z)}
  refine ⟨⟨K,?_,?_,?_,?_⟩⟩
  · have desc : K = ⋂ t : ℝ, ⋂ _ht : 0 ≤ t, {z | d ≤ E.product (model.flow t z)} := by
      ext z
      simp only [K,mem_ofPred_eq,mem_iInter]
    rw [desc]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (cont.comp (model.continuous.comp (continuous_const.prodMk continuous_id)))
  · intro s hs x hx t ht
    rw [model.add t ht s hs]
    exact hx _ (add_nonneg hs ht)
  · intro z hz i hi
    have floor := hz 0 le_rfl
    rw [model.zero] at floor
    apply (mem_support U z i).mpr
    exact (z.property.1 i).lt_of_ne' fun zero =>
      (hd.trans_le floor).ne' ((E.product_zero z).mpr ⟨⟨i,hi⟩,zero⟩)
  · intro z hz
    have pos : 0 < E.product z :=
      RealMonomialPersistence.value_positive (fun _ : chosen B r => 1) E.variablesOnPrefix z
        (fun i => (mem_support U z i.val).mp (hz i.property))
    obtain ⟨T,floor⟩ := eventually_atTop.mp (event z pos)
    filter_upwards [eventually_ge_atTop (max T 0)] with s hs
    intro t ht
    rw [model.add t ht s ((le_max_right _ _).trans hs)]
    exact floor _ (((le_max_left _ _).trans hs).trans (le_add_of_nonneg_right ht))

/-- A cycle of supports satisfying both guards would give a marked
graph above the chosen blocked prefix. Only active supports carry the
wall guard. Blockers are computed using unrestricted feasibility. -/
theorem acyclic_of_no_query (B : Interaction) (r : State)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B)) (good : Hybrid.Face → Prop)
    (none : ¬ ∃ P, Blocked (feasible B r) (rate B r) P ∧
      Marked (fun S => feasible B r S ∧ good S) (rate B r) P) :
    WallCore.Acyclic B r (fun S => good S ∧ chosen B r ⊆ S) := by
  intro cycle
  have invader : SubfaceInvader
      (fun S => feasible B r S ∧ good S ∧ chosen B r ⊆ S) (rate B r) :=
    fun S T source target sub =>
      subface_invader_of_principal B r principal S T source.1 target.1 sub
  obtain ⟨active,live,next⟩ := marked_of_cycle _ _ invader cycle
  apply none
  refine ⟨chosen B r,terminal_blocked _ _,active,live,?_⟩
  intro S hs
  obtain ⟨ne,proper,_,⟨src,ok,inc⟩,T,hit,gain,diff,_,⟨dst,ok',_⟩,edge⟩ := next S hs
  exact ⟨ne,proper,inc,⟨src,ok⟩,T,hit,gain,diff,⟨src,ok⟩,⟨dst,ok'⟩,edge⟩

theorem permanent_of_no_query {B : Interaction} (hn : ∀ i, B i i < 0)
    (ha : Admissible (graph B hn)) (r : State)
    (eq : ∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0)
    {α : Type*} [Finite α] {h : α → State} {i : α → Species}
    (valid : Valid B r h i)
    (none : ¬ ∃ P, Blocked (feasible B r) (rate B r) P ∧
      Marked (fun S => feasible B r S ∧ Allowed h i S) (rate B r) P) :
    Maths.LotkaVolterra.Permanent B r := by
  have principal := principal_of_admissible hn ha
  refine WallPermanence.permanent_of_domain hn ha r eq
    (fun S => Allowed h i S ∧ chosen B r ⊆ S)
    ⟨WallFamily.allowed_full h i,Finset.subset_univ _⟩ ?_
    (acyclic_of_no_query B r principal _ none)
  intro U _ model
  obtain ⟨walls⟩ := WallFamily.exists_domain model valid
  obtain ⟨pre⟩ := prefix_domain principal model
  exact ⟨inter walls pre⟩

/-- A realization-dependent family of wall inequalities and a guarded
query refutation suffice for the original qualitative statement. -/
theorem qualitative_of_no_query {A : Interaction} (hn : ∀ i, A i i < 0)
    (ha : Admissible (graph A hn))
    (exclude : ∀ B : Interaction, Maths.LotkaVolterra.SameSigns B A →
      ∀ r : State, (∃ q : State, (∀ i, 0 < q i) ∧ ∀ i, perCapita B r q i = 0) →
        ∃ α : Type, Finite α ∧ ∃ (h : α → State) (i : α → Species),
          Valid B r h i ∧ ¬ ∃ P, Blocked (feasible B r) (rate B r) P ∧
            Marked (fun S => feasible B r S ∧ Allowed h i S) (rate B r) P) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  intro B signs r eq
  have hb j := (signs j j).1.mpr (hn j)
  have sub : Embeds (graph B hb) (graph A hn) :=
    ⟨Function.Embedding.refl _, fun i j _ => ⟨(signs i j).2.mp, (signs i j).1.mp⟩⟩
  have adm : Admissible (graph B hb) := RelayChain.Obstructions.admissible_of_embedding sub ha
  obtain ⟨α,finite,h,i,valid,none⟩ := exclude B signs r eq
  exact permanent_of_no_query hb adm r eq valid none

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``inter, ``prefix_domain, ``acyclic_of_no_query, ``permanent_of_no_query, ``qualitative_of_no_query] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.WallPrefix
