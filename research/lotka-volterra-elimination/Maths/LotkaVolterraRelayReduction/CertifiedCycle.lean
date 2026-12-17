import Maths.LotkaVolterraRelayReduction.CertifiedConnection

/-! From rational face certificates to complete connections in the ambient LV vector field. -/
namespace Maths.LotkaVolterraRelayReduction.CertifiedCycle
open Set Filter Topology Function CertifiedFace
noncomputable section

def extend {n m : ℕ} {R : Type*} [AddCommMonoid R] (order : Fin m → Fin n)
    (x : Fin m → R) (i : Fin n) : R := ∑ j, if order j = i then x j else 0

theorem extend_at {n m : ℕ} {R : Type*} [AddCommMonoid R] {order : Fin m → Fin n}
    (inj : Injective order) (x : Fin m → R) (j : Fin m) : extend order x (order j) = x j := by
  simp [extend,inj.eq_iff]

theorem extend_off {n m : ℕ} {R : Type*} [AddCommMonoid R] {order : Fin m → Fin n}
    (x : Fin m → R) {i : Fin n} (h : ∀ j, order j ≠ i) : extend order x i = 0 := by
  simp [extend,h]

theorem extend_cast {n m : ℕ} (order : Fin m → Fin n) (x : Fin m → ℚ) (i : Fin n) :
    extend order (fun j => (x j : ℝ)) i = (extend order x i : ℚ) := by
  simp [extend,apply_ite Rat.cast]

def field {n : ℕ} (A : Fin n → Fin n → ℚ) (r : Fin n → ℚ) (x : Fin n → ℝ) (i : Fin n) :=
  x i * ((r i : ℝ) + ∑ j, (A i j : ℝ)*x j)

structure Face (n m : ℕ) where
  order : Fin m → Fin n
  data : Input (Fin m)
  source : Branch data
  target : Sink data

namespace Face
variable {n m : ℕ} (F : Face n m)

def Fits (A : Fin n → Fin n → ℚ) (r p q : Fin n → ℚ) : Prop :=
  (∀ i j, F.order i = F.order j → i = j) ∧
  (∀ i j, F.data.A i j = A (F.order i) (F.order j)) ∧ (∀ i, F.data.r i = r (F.order i)) ∧
  (∀ i, extend F.order F.source.source.node i = p i) ∧
  (∀ i, extend F.order F.target.node i = q i) ∧ (∃ i, ∀ j, F.order j ≠ i)

instance (A : Fin n → Fin n → ℚ) (r p q : Fin n → ℚ) : Decidable (F.Fits A r p q) := by
  unfold Fits; infer_instance

def Valid := F.data.Valid ∧ F.source.Valid ∧ F.target.Valid

def Conditions := F.data.Conditions ∧ F.source.Valid ∧ F.target.Valid

theorem conditions (h : F.Valid) : F.Conditions := ⟨F.data.conditions h.1, h.2⟩

theorem ambient {A : Fin n → Fin n → ℚ} {r p q : Fin n → ℚ}
    (h : F.Fits A r p q) (valid : F.Valid) :
    ∃ e : ℝ → (Fin n → ℝ), (∀ t, HasDerivAt e (field A r (e t)) t) ∧
    (∀ t i, 0 ≤ e t i) ∧ (∀ t i, 0 < e t i ↔ ∃ j, F.order j = i) ∧
    (∃ i, ∀ t, e t i = 0) ∧
    Tendsto e atBot (𝓝 (fun i => (p i : ℝ))) ∧ Tendsto e atTop (𝓝 (fun i => (q i : ℝ))) := by
  classical
  obtain ⟨M⟩ := F.data.model_exists valid.1
  obtain ⟨x,law,pos,past,future⟩ := F.source.connection valid.2.1 valid.1 F.target valid.2.2 M
  let e := fun t => extend F.order (x t).val
  have inj : Injective F.order := fun i j eq => h.1 i j eq
  have dr (t : ℝ) (j : Fin m) := hasDerivAt_pi.mp (evolution_deriv M law t) j
  have restrict (i : Fin m) (t : ℝ) :
      (∑ j, (A (F.order i) j : ℝ)*e t j) = ∑ j, (F.data.A i j : ℝ)*(x t).val j := by
    dsimp only [e,extend]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_ite,h.2.1 i j]
  have cont : Continuous (extend (R:=ℝ) F.order) := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j _
    by_cases eq : F.order j = i <;> simp only [eq,ite_true,ite_false]
    · exact continuous_apply j
    · exact continuous_const
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
  · intro t
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : ∃ j, F.order j = i
    · obtain ⟨j,rfl⟩ := hi
      have d := dr t j
      unfold field
      rw [restrict]
      simpa [e,extend_at inj,Input.field,Input.rate,Maths.SixSpeciesClassification.ResidentMeanBridge.affineGrowth,
        h.2.2.1 j] using d
    · push Not at hi
      simpa [e,field,extend_off _ hi] using hasDerivAt_const t (0:ℝ)
  · intro t i
    apply Finset.sum_nonneg
    intro j _
    split <;> first | exact (pos t j).le | rfl
  · intro t i
    by_cases hi : ∃ j, F.order j = i
    · obtain ⟨j,rfl⟩ := hi
      simp [e,extend_at inj,pos]
    · have no : ∀ j, F.order j ≠ i := fun j eq => hi ⟨j,eq⟩
      simp [e,extend_off _ no,hi]
  · obtain ⟨i,hi⟩ := h.2.2.2.2.2
    exact ⟨i,fun _ => extend_off _ hi⟩
  · have lim := cont.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp past)
    have eq : extend F.order (F.source.base valid.2.1).val = (fun i => (p i : ℝ)) := by
      funext i
      rw [← h.2.2.2.1 i,← extend_cast]; rfl
    rwa [eq] at lim
  · have lim := cont.continuousAt.tendsto.comp future
    have eq : extend F.order F.target.point = (fun i => (q i : ℝ)) := by
      funext i
      rw [← h.2.2.2.2.1 i,← extend_cast]; rfl
    rwa [eq] at lim

end Face

/-- Actual complete LV trajectories, with the specified cyclically ordered equilibria as
their limits, a constant boundary support on each edge and strict characteristic inequalities. -/
def Realizes {n k : ℕ} [NeZero k] (A : Fin n → Fin n → ℚ) (r : Fin n → ℚ)
    (node : Fin k → Fin n → ℚ) (q : Fin n → ℚ) : Prop :=
  (∀ i, 0 < q i) ∧ (∀ a, (∑ i, q i * (r i + ∑ j, A i j * node a j)) < 0) ∧
  (∀ a b, a ≠ b → ∃ i, node a i ≠ node b i) ∧
  ∃ edge : Fin k → ℝ → (Fin n → ℝ), ∀ a,
    (∀ t, HasDerivAt (edge a) (field A r (edge a t)) t) ∧
    (∀ t i, 0 ≤ edge a t i) ∧ (∃ i, ∀ t, edge a t i = 0) ∧
    (∀ s t i, 0 < edge a s i ↔ 0 < edge a t i) ∧
    Tendsto (edge a) atBot (𝓝 (fun i => (node a i : ℝ))) ∧
    Tendsto (edge a) atTop (𝓝 (fun i => (node (a+1) i : ℝ)))

structure Packet (n m k : ℕ) where
  A : Fin n → Fin n → ℚ
  r : Fin n → ℚ
  q : Fin n → ℚ
  node : Fin k → Fin n → ℚ
  face : Fin k → Face n m

namespace Packet
variable {n m k : ℕ} [NeZero k] (C : Packet n m k)

def Fits : Prop :=
  (∀ a, (C.face a).Fits C.A C.r (C.node a) (C.node (a+1))) ∧
  (∀ i, 0 < C.q i) ∧ (∀ a, (∑ i, C.q i * (C.r i + ∑ j, C.A i j * C.node a j)) < 0) ∧
  (∀ a b, a ≠ b → ∃ i, C.node a i ≠ C.node b i)

instance : Decidable C.Fits := by unfold Fits; infer_instance

theorem realizes (h : C.Fits) (valid : ∀ a, (C.face a).Valid) : Realizes C.A C.r C.node C.q := by
  choose e de nn supp absent past future using fun a => (C.face a).ambient (h.1 a) (valid a)
  exact ⟨h.2.1,h.2.2.1,h.2.2.2,e,fun a => ⟨de a,nn a,absent a,
    fun s t i => (supp a s i).trans (supp a t i).symm,past a,future a⟩⟩

end Packet
end
end Maths.LotkaVolterraRelayReduction.CertifiedCycle
