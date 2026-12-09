import Maths.LotkaVolterraObstructions.BranchOrbit
import Maths.LotkaVolterraObstructions.FaceEndpoints
import Maths.LotkaVolterraObstructions.NodeRigidity

/-! An actual bounded all-real connection between each pair of successive
physical boundary equilibria, for every relay number (including zero). -/
namespace RelayChain.Cycle
open Family ThreeCore Branch Set Filter Topology
noncomputable section

def absent (m : ℕ) : Fin 4 → Finset (Species m) :=
  ![abAbsent m, bcAbsent m, {.inl 2}, eaAbsent m]

def point (m : ℕ) (k : Fin 4) : Orthant m := ⟨node m k,node_nonnegative m k⟩

theorem source_face (m : ℕ) (k : Fin 4) :
    OnFace (node m k) (insert (.inl (invader k)) (absent m k)) := by
  constructor
  · intro j hj
    cases j with
    | inl c => fin_cases k <;> fin_cases c <;> norm_num [absent,abAbsent,bcAbsent,eaAbsent,invader,node,lift,nodeCore] at *
    | inr r => fin_cases k <;> simp [absent,abAbsent,bcAbsent,eaAbsent] at hj
  · intro j hj
    cases j with
    | inl c => fin_cases k <;> fin_cases c <;> norm_num [absent,abAbsent,bcAbsent,eaAbsent,invader,node,lift,nodeCore] at *
    | inr r => exact node_relay_pos m k r

theorem absent_nonempty (m : ℕ) (k : Fin 4) : (absent m k).Nonempty := by
  fin_cases k
  · exact ⟨.inl 1,by simp [absent,abAbsent]⟩
  · exact ⟨.inl 4,by simp [absent,bcAbsent]⟩
  · exact ⟨.inl 2,by simp [absent]⟩
  · exact ⟨.inl 3,by simp [absent,eaAbsent]⟩

theorem invader_not_absent (m : ℕ) (k : Fin 4) :
    (.inl (invader k) : Species m) ∉ absent m k := by
  fin_cases k <;> simp [absent,invader,abAbsent,bcAbsent,eaAbsent]

theorem face_orbit (m : ℕ) (k : Fin 4) :
    ∃ x : ℝ → Orthant m, (∀ t, ∀ s ≥ 0, x (t+s) = flow s (x t)) ∧
      (∀ t, OnFace (x t).val (absent m k)) ∧
      Tendsto x atBot (𝓝 (point m k)) ∧ Tendsto x atTop (𝓝 (point m (k+1))) := by
  let i : Species m := .inl (invader k)
  let S := absent m k
  have src := source_face m k
  apply face_orbit_of_rigidity (point m k) (point m (k+1)) (i:=i) (S:=S)
  · intro eq
    have same := congrArg (fun z : Orthant m => z.val i) eq
    have zero := src.1 i (Finset.mem_insert_self ..)
    have target : 0 < node m (k+1) i := by fin_cases k <;> norm_num [i,invader,node,lift,nodeCore]
    exact target.ne' (same.trans zero)
  · exact node_equilibrium m k
  · exact src
  · fin_cases k <;> simp [i,S,absent,invader,abAbsent,bcAbsent,eaAbsent]
  · exact (positive_rate_iff m k i).mpr rfl
  · apply NodeRigidity.node_rigid
    intro j zero
    by_contra h
    exact (src.2 j h).ne' zero
  · intro x hx hz
    fin_cases k
    · exact FaceEndpoints.tends_to_B hx hz
    · exact FaceEndpoints.tends_to_C hx hz
    · apply HardFace.tends_to_E hx
      exact ⟨hz.1 _ (by simp [S,absent]),fun j ne => hz.2 _ (by simpa [S,absent] using ne)⟩
    · exact FaceEndpoints.tends_to_A hx hz

/-- Fix one of the actual complete orbits constructed on each connecting face. -/
def edge (m : ℕ) (k : Fin 4) : ℝ → Orthant m := Classical.choose (face_orbit m k)

theorem edge_translate (m : ℕ) (k : Fin 4) (a t : ℝ) (ht : 0 ≤ t) :
    edge m k (a+t) = flow t (edge m k a) := (Classical.choose_spec (face_orbit m k)).1 a t ht

theorem edge_face (m : ℕ) (k : Fin 4) (t : ℝ) : OnFace (edge m k t).val (absent m k) :=
  (Classical.choose_spec (face_orbit m k)).2.1 t

theorem edge_src (m : ℕ) (k : Fin 4) : Tendsto (edge m k) atBot (𝓝 (point m k)) :=
  (Classical.choose_spec (face_orbit m k)).2.2.1

theorem edge_tgt (m : ℕ) (k : Fin 4) : Tendsto (edge m k) atTop (𝓝 (point m (k+1))) :=
  (Classical.choose_spec (face_orbit m k)).2.2.2

theorem edge_ode (m : ℕ) (k : Fin 4) (t : ℝ) : HasDerivAt (fun s => (edge m k s).val)
    (field (edge m k t).val) t := complete_deriv (edge_translate m k) t

theorem continuous_edge (m : ℕ) (k : Fin 4) : Continuous (edge m k) :=
  continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun t => (edge_ode m k t).continuousAt)

/-- Every arrow A→B→C→E→A has a genuine complete boundary orbit. -/
theorem connection (m : ℕ) (k : Fin 4) : BoundaryConnection (node m k) (node m (k+1)) := by
  obtain ⟨j,hj⟩ := absent_nonempty m k
  exact ⟨fun t => (edge m k t).val,edge_ode m k,fun t => ⟨(edge m k t).2,j,(edge_face m k t).1 j hj⟩,
    tendsto_subtype_rng.mp (edge_src m k),tendsto_subtype_rng.mp (edge_tgt m k)⟩

end
end RelayChain.Cycle

#print axioms RelayChain.Cycle.connection
