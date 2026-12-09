import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebra and differentiation for the arbitrary-length relay family in
research/lotka-volterra-obstructions/proof.md. -/

namespace RelayChain

/-- The virtual input is 12*x₂, followed by the relay values in path order. -/
def finalValue (input : ℝ) : List ℝ → ℝ
  | [] => input
  | z :: rest => finalValue z rest

def relayRates (input : ℝ) : List ℝ → List ℝ
  | [] => []
  | z :: rest => (1 + input - z) :: relayRates z rest

def fifthRate (input x₅ : ℝ) (zs : List ℝ) : ℝ :=
  -((zs.length : ℝ) + 2) + finalValue input zs - x₅

theorem telescope (zs : List ℝ) (input : ℝ) :
    (relayRates input zs).sum = (zs.length : ℝ) + input - finalValue input zs := by
  induction zs generalizing input with
  | nil => simp [relayRates, finalValue]
  | cons z rest ih =>
    simp only [relayRates, List.sum_cons, ih, List.length_cons, Nat.cast_succ, finalValue]
    ring

theorem effectiveRate (zs : List ℝ) (x₂ x₅ : ℝ) :
    fifthRate (12*x₂) x₅ zs + (relayRates (12*x₂) zs).sum = -2 + 12*x₂ - x₅ := by
  rw [telescope]
  unfold fifthRate
  ring

theorem hardFaceRate (zs : List ℝ) (x₁ x₂ x₄ x₅ : ℝ) :
    144*(1-x₁+x₂) - 72*(3-2*x₁-2*x₂+12*x₄) + (1-x₄-24*x₅)
      - 24*(fifthRate (12*x₂) x₅ zs + (relayRates (12*x₂) zs).sum) =
      -23-865*x₄ := by
  rw [effectiveRate]
  ring

/-- Unit-speed relay equations and positivity at one specified time. -/
def ChainAt (t input : ℝ) : List (ℝ → ℝ) → Prop
  | [] => True
  | u :: rest =>
    0 < u t ∧ HasDerivAt u (u t * (1 + input - u t)) t ∧ ChainAt t (u t) rest

noncomputable def logSum : List (ℝ → ℝ) → ℝ → ℝ
  | [] => fun _ => 0
  | u :: rest => fun t => Real.log (u t) + logSum rest t

theorem logRate {u : ℝ → ℝ} {t rate : ℝ} (hu : 0 < u t)
    (h : HasDerivAt u (u t * rate) t) :
    HasDerivAt (fun s => Real.log (u s)) rate t := by
  convert h.log hu.ne' using 1
  field_simp

theorem logSumDeriv (us : List (ℝ → ℝ)) (t input : ℝ) (h : ChainAt t input us) :
    HasDerivAt (logSum us) (relayRates input (us.map (fun u => u t))).sum t := by
  induction us generalizing input with
  | nil => simpa [logSum, relayRates] using (hasDerivAt_const t (0 : ℝ))
  | cons u rest ih =>
    obtain ⟨hp, hu, hr⟩ := h
    exact (logRate hp hu).add (ih (u t) hr)

noncomputable def logRatio (x₁ x₂ x₄ x₅ : ℝ → ℝ) (zs : List (ℝ → ℝ)) (t : ℝ) :=
  144*Real.log (x₁ t) - 72*Real.log (x₂ t) + Real.log (x₄ t)
    - 24*(Real.log (x₅ t) + logSum zs t)

/-- On x₃ = 0, differentiate the log ratio along the actual positive coordinate
equations. The relay values are unrestricted away from equilibria. -/
theorem logRatioDeriv (x₁ x₂ x₄ x₅ : ℝ → ℝ) (zs : List (ℝ → ℝ)) (t : ℝ)
    (p₁ : 0 < x₁ t) (p₂ : 0 < x₂ t) (p₄ : 0 < x₄ t) (p₅ : 0 < x₅ t)
    (h₁ : HasDerivAt x₁ (x₁ t * (1-x₁ t+x₂ t)) t)
    (h₂ : HasDerivAt x₂ (x₂ t * (3-2*x₁ t-2*x₂ t+12*x₄ t)) t)
    (h₄ : HasDerivAt x₄ (x₄ t * (1-x₄ t-24*x₅ t)) t)
    (h₅ : HasDerivAt x₅ (x₅ t * fifthRate (12*x₂ t) (x₅ t) (zs.map (fun u => u t))) t)
    (hz : ChainAt t (12*x₂ t) zs) :
    HasDerivAt (logRatio x₁ x₂ x₄ x₅ zs) (-23-865*x₄ t) t := by
  rw [← hardFaceRate (zs.map (fun u => u t)) (x₁ t) (x₂ t) (x₄ t) (x₅ t)]
  exact ((((logRate p₁ h₁).const_mul 144).sub ((logRate p₂ h₂).const_mul 72)).add
    (logRate p₄ h₄)).sub (((logRate p₅ h₅).add (logSumDeriv zs t (12*x₂ t) hz)).const_mul 24)

/-- The drift in the preceding theorem implies exponential decay of the ratio.
Only differentiability along the positive-time trajectory is needed here. -/
theorem ratioDecay {L x₄ : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt L (-23-865*x₄ t) t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ x₄ t) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (L t) ≤ Real.exp (L 0) * Real.exp (-23*t) := by
  have hdiff (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun u => L u + 23*u) ((-23-865*x₄ s)+23*1) s :=
    (hd s hs).add ((hasDerivAt_id s).const_mul 23)
  have hmono : AntitoneOn (fun u => L u + 23*u) (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdiff s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => by linarith [hp s (interior_subset hs)])
  have bound := hmono (show (0 : ℝ) ≤ 0 from le_rfl) ht ht
  change L t + 23*t ≤ L 0 + 23*0 at bound
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Enumerate the host as the feedback loop in path order (2, relays, 5, 4),
followed by the two off-loop species (1, 3). -/
abbrev Vertex (m : ℕ) := Sum (Fin (m+3)) (Fin 2)

theorem missesLoopVertex {m k : ℕ} {V : Type*} [Fintype V] (f : V → Vertex m)
    (small : Fintype.card V ≤ k) (long : k < m+3) :
    ∃ j : Fin (m+3), ∀ v : V, f v ≠ Sum.inl j := by
  classical
  by_contra! covered
  choose pick hp using covered
  have inj : Function.Injective pick := by
    intro i j hij
    apply Sum.inl.inj (α := Fin (m+3)) (β := Fin 2)
    rw [← hp i, ← hp j, hij]
  have bound := Fintype.card_le_of_injective pick inj
  rw [Fintype.card_fin] at bound
  omega

theorem missesLoopAtChosenLength (k : ℕ) {V : Type*} [Fintype V]
    (f : V → Vertex (k-2)) (small : Fintype.card V ≤ k) :
    ∃ j : Fin ((k-2)+3), ∀ v : V, f v ≠ Sum.inl j :=
  missesLoopVertex f small (by omega)

end RelayChain

#print axioms RelayChain.logRatioDeriv
#print axioms RelayChain.ratioDecay
#print axioms RelayChain.missesLoopAtChosenLength
