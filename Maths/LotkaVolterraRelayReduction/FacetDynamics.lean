import Maths.LotkaVolterraRelayReduction.CertifiedCycle
import Maths.LotkaVolterraRelayReduction.CertifiedHistory

namespace Maths.LotkaVolterraRelayReduction.CertifiedCycle
open Set Filter Topology Function CertifiedFace RelayChain.BoxFlow
noncomputable section
variable {n m k : ℕ} [NeZero n] [NeZero k]

structure Geometry (n k : ℕ) where
  cap : Fin n → ℚ
  facetOf : Fin n → Fin k

namespace Geometry
variable (C : Packet n m k) (G : Geometry n k)

/-- Only the coefficients and caps of this input are used for the ambient semiflow. -/
def ambient : Input (Fin n) where
  A := C.A
  r := C.r
  cap := G.cap
  loser := 0
  weight := fun _ => 0
  loss := fun _ => 0
  dual := fun _ _ => 0
  reject := fun _ => false

def covers (d : Fin n) := ∀ j, j ≠ d → ∃ i, (C.face (G.facetOf d)).order i = j

def allowed (P : Fin n → Prop) : Prop := ∀ d, P d ∨
  (G.covers C d ∧
    ((∀ i ≠ (C.face (G.facetOf d)).source.invader, P ((C.face (G.facetOf d)).order i)) ∨
     (∀ i ≠ (C.face (G.facetOf d)).data.loser, P ((C.face (G.facetOf d)).order i))))

instance (P : Fin n → Prop) [DecidablePred P] : Decidable (G.allowed C P) := by
  unfold allowed covers; infer_instance

def Valid : Prop :=
  (G.ambient C).Caps ∧ (∀ a i, (C.face a).data.cap i = G.cap ((C.face a).order i)) ∧
  (∀ a, G.allowed C (fun i => ∃ j, (C.face a).order j = i)) ∧
  (∀ a, G.allowed C (fun i => 0 < C.node a i))

instance : Decidable (G.Valid C) := by unfold Valid; infer_instance

variable {C G} {a : Fin k}
abbrev Space (C : Packet n m k) (G : Geometry n k) := Box (G.ambient C).upper
abbrev Side (C : Packet n m k) (a : Fin k) := Box (C.face a).data.upper

omit [NeZero n] in
theorem inj (fits : C.Fits) (a : Fin k) : Injective (C.face a).order :=
  fun i j eq => (fits.1 a).1 i j eq

def lift (fit : C.Fits) (geo : G.Valid C) (z : Side C a) : Space C G :=
  ⟨extend (C.face a).order z.val, by
    constructor <;> intro i <;> by_cases mem : ∃ j, (C.face a).order j = i
    · obtain ⟨j,rfl⟩ := mem; rw [extend_at (inj fit a)]; exact z.property.1 j
    · rw [extend_off _ (fun j eq => mem ⟨j,eq⟩)]; rfl
    · obtain ⟨j,rfl⟩ := mem; rw [extend_at (inj fit a)]
      change _ ≤ (G.cap _ : ℝ); rw [← geo.2.1]; exact z.property.2 j
    · rw [extend_off _ (fun j eq => mem ⟨j,eq⟩)]
      change (0:ℝ) ≤ ((G.ambient C).cap i : ℝ)
      exact_mod_cast (geo.1 i).1.le⟩

def restrict (geo : G.Valid C) (a : Fin k) (z : Space C G) : Side C a :=
  ⟨fun j => z.val ((C.face a).order j),fun j => z.property.1 _,fun j => by
    change _ ≤ ((C.face a).data.cap j : ℝ)
    rw [geo.2.1]; exact z.property.2 _⟩

theorem continuous_lift (fit : C.Fits) (geo : G.Valid C) (a : Fin k) :
    Continuous (lift (a:=a) fit geo) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro j _
  by_cases eq : (C.face a).order j = i <;> simp only [eq,ite_true,ite_false]
  · exact (continuous_apply j).comp continuous_subtype_val
  · exact continuous_const

omit [NeZero k] in
theorem continuous_restrict (geo : G.Valid C) (a : Fin k) : Continuous (restrict geo a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => (continuous_apply ((C.face a).order j)).comp continuous_subtype_val

theorem lift_restrict (fit : C.Fits) (geo : G.Valid C) (d : Fin n) (cover : G.covers C d)
    (z : Space C G) (hz : z.val d = 0) : lift fit geo (restrict geo (G.facetOf d) z) = z := by
  apply Subtype.ext
  funext i
  by_cases mem : ∃ j, (C.face (G.facetOf d)).order j = i
  · obtain ⟨j,rfl⟩ := mem; exact extend_at (inj fit _) _ _
  · have eq : i = d := Classical.byContradiction fun ne => mem (cover _ ne)
    change extend _ _ _ = _; rw [extend_off _ (fun j h => mem ⟨j,h⟩),eq,hz]

theorem rate_lift (fit : C.Fits) (geo : G.Valid C) (z : Side C a) (i : Fin m) :
    (G.ambient C).rate (lift fit geo z).val ((C.face a).order i) = (C.face a).data.rate z.val i := by
  change (C.r _ : ℝ) + ∑ j, (C.A _ j : ℝ)*extend (C.face a).order z.val j =
    ((C.face a).data.r i : ℝ) + ∑ j, ((C.face a).data.A i j : ℝ)*z.val j
  rw [(fit.1 a).2.2.1]
  congr 1
  dsimp only [extend]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_ite,(fit.1 a).2.1]

theorem evolution_of_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Input ι}
    (M : Model D.field D.upper) (x : ℝ → Box D.upper)
    (deriv : ∀ t, HasDerivAt (fun s => (x s).val) (D.field (x t).val) t) : Evolution M x := by
  intro t s hs
  apply Subtype.ext
  apply M.agrees (fun u => (x (t+u)).val) _ _ (by simp) s hs
  intro u _
  simpa [Function.comp_def] using (deriv (t+u)).scomp u ((hasDerivAt_id u).const_add t)

theorem lift_law (fit : C.Fits) (geo : G.Valid C)
    (M : Model (G.ambient C).field (G.ambient C).upper)
    (N : Model (C.face a).data.field (C.face a).data.upper) (e : ℝ → Side C a)
    (law : Evolution N e) : Evolution M (fun t => lift fit geo (e t)) := by
  apply evolution_of_deriv
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  by_cases mem : ∃ j, (C.face a).order j = i
  · obtain ⟨j,rfl⟩ := mem
    change HasDerivAt _ ((lift fit geo (e t)).val _ * _) t
    rw [rate_lift]
    simpa [lift,extend_at (inj fit a),Input.field] using hasDerivAt_pi.mp (evolution_deriv N law t) j
  · have off (u : ℝ) : (lift fit geo (e u)).val i = 0 := extend_off _ (fun j eq => mem ⟨j,eq⟩)
    simpa [Input.field,off] using (hasDerivAt_const t (0:ℝ))

theorem restrict_law (fit : C.Fits) (geo : G.Valid C) (d : Fin n) (cover : G.covers C d)
    (M : Model (G.ambient C).field (G.ambient C).upper) (x : ℝ → Space C G) (law : Evolution M x)
    (absent : ∀ t, (x t).val d = 0)
    (N : Model (C.face (G.facetOf d)).data.field (C.face (G.facetOf d)).data.upper) :
    Evolution N (fun t => restrict geo (G.facetOf d) (x t)) := by
  apply evolution_of_deriv
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  have deriv := hasDerivAt_pi.mp (evolution_deriv M law t) ((C.face (G.facetOf d)).order i)
  have eq := rate_lift fit geo (restrict geo (G.facetOf d) (x t)) i
  rw [lift_restrict fit geo d cover _ (absent t)] at eq
  change HasDerivAt _ ((x t).val _ * _) t
  rw [← eq]
  exact deriv

end Geometry
end
end Maths.LotkaVolterraRelayReduction.CertifiedCycle
