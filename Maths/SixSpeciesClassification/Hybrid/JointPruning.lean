import Maths.SixSpeciesClassification.Hybrid.JointAnchor
import Maths.SixSpeciesClassification.JointCriterion

/-! Iterated necessary edge tests. A joint law on an actual returning edge
can use only supports in its current strong component. The graph used for
this restriction may itself depend on earlier joint-law tests. -/
namespace Maths.SixSpeciesClassification.CondensedReturns.JointAnchor
open Maths.Counterexample ProfileACompactFlow ProfileAAmbientResidentCores
  CondensedResidentCores CondensedFacetTransport
open ProfileAUVWMixtures (Mask resident)
open CompactBoxFlow (Box)
open Set Relation

variable {σ : Equiv.Perm (Fin 6)} {B : Interaction} {r U : State}
  {model : CompactBoxFlow.Model (vectorField B r) U}
  {K : Set (Box U)} {D : Data B r U model} {ds : List Record}
  {G : Mask → Mask → Prop}

/-- One law for both endpoints, with every positive-mass support in the
strong component of the source in the current graph G. -/
def Within (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (ds : List Record)
    (G : Mask → Mask → Prop) (a b : Mask) : Prop :=
  ∃ v : LocalMixture σ B r (combine ds),
    (∀ i, (resident a i = true ∨ resident b i = true) → mixtureRate σ B r v.w i = 0) ∧
    ∀ t, 0 < v.w t → ReflTransGen G a t ∧ ReflTransGen G t a

/-- Each refinement only needs to preserve returning edges that admit a
component-supported joint law. Enlarge the graph if convenient. -/
inductive Derived (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (ds : List Record) :
    (Mask → Mask → Prop) → Prop where
  | initial : Derived σ B r ds (Permits σ B r ds)
  | restrict {P Q : Mask → Mask → Prop} (old : Derived σ B r ds P)
      (keep : ∀ a b, P a b → ReflTransGen P b a → Within σ B r ds P a b → Q a b) :
      Derived σ B r ds Q

/-- The distinguished vertex c is an actual resident core hit by the law.
Only edges on a return through c are tracked. -/
def Tracks (σ : Equiv.Perm (Fin 6)) (E : Mask → Mask → Prop)
    (c : Mask) (G : Mask → Mask → Prop) : Prop :=
  ∀ a b, ReflTransGen E c a → E a b → ReflTransGen E b c → G (encode σ a) (encode σ b)

theorem Tracks.path {E : Mask → Mask → Prop} {c a b : Mask} (h : Tracks σ E c G)
    (pre : ReflTransGen E c a) (run : ReflTransGen E a b) (post : ReflTransGen E b c) :
    ReflTransGen G (encode σ a) (encode σ b) := by
  induction run with
  | refl => exact .refl
  | tail init edge ih =>
    exact (ih (ReflTransGen.head edge post)).tail (h _ _ (pre.trans init) edge post)

theorem Derived.tracks (d : Derived σ B r ds G) (w : Witness σ ds D K)
    {c : Mask} (hc : (cores D K c).Nonempty) :
    Tracks σ (connection D K) c G := by
  induction d with
  | initial => exact fun _ _ pre edge post => w.step edge (post.trans pre)
  | restrict _ keep ih =>
    intro a b pre edge post
    have back := post.trans pre
    apply keep _ _ (ih a b pre edge post)
      (ih.path (pre.tail edge) back (ReflTransGen.head edge post))
    obtain ⟨v,hit,zero⟩ := w.joint edge
    refine ⟨v,?_,?_⟩
    · intro i hi
      apply zero i
      rcases hi with ha | hb
      · have h := (mem_display σ (encode σ a) i).mpr ha
        rw [Equiv.symm_apply_apply] at h
        exact .inl h
      · have h := (mem_display σ (encode σ b) i).mpr hb
        rw [Equiv.symm_apply_apply] at h
        exact .inr h
    · intro t ht
      have f := w.reach _ _ hc (hit t ht)
      have g := w.reach _ _ (hit t ht) hc
      have ret := ReflTransGen.head edge post
      constructor
      · simpa only [Equiv.apply_symm_apply] using ih.path pre (ret.trans f) g
      · simpa only [Equiv.apply_symm_apply] using ih.path f (g.trans pre) ret

theorem Derived.connected (d : Derived σ B r ds G) (w : Witness σ ds D K)
    {v : WeightedFaces σ B r} (hit : Hits D K v)
    {s t : Mask} (hs : 0 < v.w s) (ht : 0 < v.w t) : ReflTransGen G s t := by
  have f := w.reach _ _ (hit s hs) (hit t ht)
  have g := w.reach _ _ (hit t ht) (hit s hs)
  simpa only [Equiv.apply_symm_apply] using (d.tracks w (hit s hs)).path .refl f g

/-- An arbitrary finite chain of justified refinements ending in a strict
rank. The rank is allowed to repeat on unrelated vertices. -/
def Ranked (σ : Equiv.Perm (Fin 6)) (B : Interaction) (r : State) (ds : List Record) : Prop :=
  ∃ G, Derived σ B r ds G ∧ ∃ rank : Mask → ℕ, ∀ s t, G s t → rank s < rank t

theorem Ranked.direct (rank : Mask → ℕ)
    (step : ∀ s t, Permits σ B r ds s t → rank s < rank t) : Ranked σ B r ds :=
  ⟨_,.initial,rank,step⟩

private theorem strict_along {rank : Mask → ℕ}
    (step : ∀ s t, G s t → rank s < rank t) {s t : Mask}
    (path : ReflTransGen G s t) : s = t ∨ rank s < rank t := by
  induction path with
  | refl => exact .inl rfl
  | tail _ edge ih =>
    right
    rcases ih with rfl | lt
    · exact step _ _ edge
    · exact lt_trans lt (step _ _ edge)

theorem Ranked.excludes (ranked : Ranked σ B r ds) (w : Witness σ ds D K)
    (principal : PrincipalGrowth.PrincipalPositive 6 (-B))
    (equilibrium : HasPositiveEquilibrium B r) : False := by
  obtain ⟨_,d,_,step⟩ := ranked
  obtain ⟨x,hx⟩ := w.inhabited
  obtain ⟨v,hit,_⟩ := w.laws ⟨x,hx⟩
  obtain ⟨s,hs⟩ := SaturatedCompensation.exists_positive_weight_of_sum_pos v.w
    (by rw [v.mass]; exact zero_lt_one)
  apply v.toWeightedFaces.not_singleton principal equilibrium ((encode σ).symm s)
  intro t ht
  apply congrArg (encode σ).symm
  rcases strict_along step (d.connected w hit ht hs) with eq | lt
  · exact eq
  rcases strict_along step (d.connected w hit hs ht) with eq | gt
  · exact eq.symm
  exact False.elim (lt_asymm lt gt)

/-- A realization-wise implication for an exact signed row. Only its facet
and return coverage and the ranks on possible true record lists are needed. -/
theorem qualitative_of_pruning (e : Entry)
    (facet : ∀ v, ¬ CondensedFacetRules.Valid e.key.1 e.key.2 v)
    (cycles : GraphDecision.cycleAccepts (signed e.key.1 e.key.2) = true)
    (returns : Refuted e.key.1 e.key.2 e.records)
    (valid : e.valid = true)
    (verified : ∀ (B : Interaction) (r q : State),
      Realizes e.key.1 e.key.2 B →
      (∀ i, 0 < q i) → (∀ i, perCapita B r q i = 0) →
      PrincipalGrowth.PrincipalPositive 6 (-B) →
      ∀ ds : List Record, ds ≠ [] → ds.Sublist e.records →
      (∀ d ∈ ds, ∀ t ∈ ds, Compatible d t) → ClosedSigns e ds →
      (combine ds).agrees (positive (Equiv.refl _) B r) → Ranked (Equiv.refl _) B r ds)
    (A : Interaction) (matchesA : Realizes e.key.1 e.key.2 A) :
    Maths.LotkaVolterra.QualitativelyPermanent A := by
  apply (ecological_iff_common A).mp
  apply (ecological_iff_of_admissible (diagonal matchesA) (admissible matchesA cycles)).mpr
  intro B same r equilibrium
  have signs : Realizes e.key.1 e.key.2 B := by
    intro i j
    have h := same i j
    refine ⟨?_,fun h₁ => h.2.mpr ((matchesA i j).2.1 h₁),fun h₂ => h.1.mpr ((matchesA i j).2.2 h₂)⟩
    intro absent
    rw [(matchesA i j).1 absent] at h
    exact le_antisymm (le_of_not_gt (mt h.2.mp (lt_irrefl _)))
      (le_of_not_gt (mt h.1.mp (lt_irrefl _)))
  have flow := GroupedRows.return_flow_of_row (e := e) (r := r) facet cycles returns
    valid signs equilibrium
  have adm : RelayChain.Obstructions.Admissible (graph B (diagonal signs)) :=
    CondensedFacetTransport.admissible signs cycles
  by_contra bad
  obtain ⟨chosen,ne,sub,truth,compatible,agree,_⟩ :=
    failure_joint_paths (diagonal signs) adm equilibrium valid flow bad
  obtain ⟨_,_,_,_,w⟩ := failure_witness (diagonal signs) adm equilibrium flow truth bad
  obtain ⟨q,hq,eq⟩ := equilibrium
  have principal := principal_of_admissible (diagonal signs) adm
  have ranked := verified B r q signs hq eq principal chosen ne sub compatible
    (closed_under_inclusion chosen truth) agree
  exact ranked.excludes w principal ⟨q,hq,eq⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``Tracks.path, ``Derived.tracks, ``Derived.connected, ``Ranked.direct,
      ``Ranked.excludes, ``qualitative_of_pruning] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.CondensedReturns.JointAnchor
