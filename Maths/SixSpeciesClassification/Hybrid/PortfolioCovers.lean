import Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor
import Maths.SixSpeciesClassification.Hybrid.PortfolioFirstResident

/-! A list of active masks covering all species cannot live on a single
proper coordinate face. On the other branch at least one active vertex must
lie outside the eight-face group, by the actual resident equations. -/
namespace Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor

open Maths.Counterexample Trace414
open ProfileAFormalFaces (formalFace_unique_of_principal)
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask)
open ProfileAUVWClauses
open AveragedFamilyClauses (Literal holds)

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def outside : List Mask :=
  faces.filter (fun s => decide (maskFace s.val ∉ PortfolioFirstResident.group))

def cover (ss : List Mask) : List Literal :=
  ss.map (fun s => ((Atom.active s).code,false)) ++
    outside.map (fun s => ((Atom.active s).code,true))

def Covers (v : Nat → Prop) : Prop :=
  ∀ ss : List Mask, (∀ i : Species, ∃ s ∈ ss, i ∈ maskFace s.val) →
    ∃ l ∈ cover ss, holds v l

variable {B : Interaction} {r : State} {a : Face → Prop}

theorem covers_of_missing {k : Species} (missing : ∀ S, a S → k ∉ S) :
    Covers (base B r a) := by
  intro ss spans
  obtain ⟨s,hs,hk⟩ := spans k
  refine ⟨((Atom.active s).code,false),List.mem_append.mpr
    (Or.inl (List.mem_map.mpr ⟨s,hs,rfl⟩)),?_⟩
  change ¬ base B r a (Atom.active s).code
  exact fun live => missing _ ((active B r a s).mp live) hk

theorem Witness.covers_of_outside (h : Witness B r a) {S : Face} (hs : a S)
    (out : S ∉ PortfolioFirstResident.group) : Covers (base B r a) := by
  intro ss _
  obtain ⟨s,eq⟩ := ProfileAStateSupport.maskFace_surjective S
  rw [← eq] at hs out
  have mem : s ∈ outside :=
    List.mem_filter.mpr ⟨WeakReal.listed B r a h.family s hs,decide_eq_true out⟩
  refine ⟨((Atom.active s).code,true),List.mem_append.mpr
    (Or.inr (List.mem_map.mpr ⟨s,mem,rfl⟩)),?_⟩
  exact (active B r a s).mpr hs

/-- A single assignment satisfies all graph, strict-gain, incoming and
cover clauses. The two real alternatives can therefore be excluded by the
same Boolean refutation. -/
theorem required
    (exclude : ∀ (B : Interaction) (r : State) (v : Nat → Prop),
      (∀ i, B i i < 0) → WallOptional.Fits (0x7e51e2104,0x540140100) B →
      PrincipalGrowth.PrincipalPositive 6 (-B) → Low v B r → WallClauses.Active v B r →
      (GraphRules v ∧ Strict v ∧ Incoming v ∧ Covers v) → False) :
    WallInput.Required (0x7e51e2104,0x540140100) := by
  intro B r diag fit principal eq
  have full : feasible B r Finset.univ := by
    obtain ⟨q,hq,zero⟩ := eq
    have unique := formalFace_unique_of_principal B r principal Finset.univ q
      (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => zero i)
    intro i _
    rw [← unique]
    exact hq i
  have no (a : Face → Prop) (h : Witness B r a) (hc : Covers (base B r a)) : False :=
    exclude B r (base B r a) diag fit principal (low B r a) h.allowed
      ⟨h.graph principal full,h.strict principal,h.incoming,hc⟩
  constructor
  · intro k cyc
    obtain ⟨a,h,missing⟩ := of_cycle (B := B) (r := r) (k := k) cyc
    exact no a h (covers_of_missing missing)
  · intro comp
    obtain ⟨a,w,h,nn,total,subset,mean⟩ := of_compensated comp
    refine PortfolioFirstResident.not_saturated diag fit principal eq w nn total ?_ mean
    intro S pos
    by_contra outsideGroup
    exact no a h (h.covers_of_outside (subset S pos) outsideGroup)

open Lean Elab Command in
run_cmd do
  for decl in #[``covers_of_missing,``Witness.covers_of_outside,``required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.PortfolioPredecessor
