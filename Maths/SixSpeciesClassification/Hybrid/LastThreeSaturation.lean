import Maths.SixSpeciesClassification.Hybrid.LastThreeOrdered

/-! All 890 saturation clauses. On the proper branch the missing
coordinate is shared by all active faces. In the mixture branch the
summary of every strictly positive rate is a genuinely weighted loss. -/
namespace Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
open Maths.Counterexample
open ProfileARowCertificates (maskFace)
open ProfileAUVWMixtures (Mask resident)
open ProfileAUVWGeometry (present_iff)
open ProfileAUVWClauses (Atom flag faces)
open AveragedFamilyClauses (Literal holds)
open TraceBlocks (Clauses All)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {B : Interaction} {r : State} {a : Face → Prop} {w : Face → ℝ} {v u : Nat → Prop}

open ProfileAFormalFaces (formalRate_resident_of_principal)
variable (d : Layout)

def missingRows : Clauses :=
  [[(d.proper,false)] ++ (List.finRange 6).map (fun i => (d.sat+i.val,true))] ++
  (List.finRange 6).flatMap fun i =>
    (faces.filter fun s => resident s i).map fun s => [(d.sat+i.val,false),((Atom.active s).code,false)]

def chosenRows : Clauses :=
  [[(d.proper,true)] ++ faces.map (fun s => ((Atom.chosen s).code,true))] ++
  faces.flatMap fun s =>
    [[((Atom.chosen s).code,false),(d.proper,false)],
     [((Atom.chosen s).code,false),((Atom.active s).code,true)]]

def lossRows (i : Species) : Clauses :=
  (absentMasks i).flatMap (fun s =>
    [[(d.sat + 6 + slot i s,false),((Atom.chosen s).code,true)],
     [(d.sat + 6 + slot i s,false),((flag s i false).code,true)]]) ++
  (absentMasks i).map fun s =>
    [((Atom.chosen s).code,false),((flag s i true).code,false)] ++
    (absentMasks i).map fun t => (d.sat + 6 + slot i t,true)

def saturation : Clauses :=
  missingRows d ++ chosenRows d ++ (List.finRange 6).flatMap (lossRows d)

theorem missing_sound (e : Evidence B r a w) (p : Primaries B r a w v)
    (aux : Aux d B r a w v) : All v (missingRows d) := by
  apply all_append
  · apply all_one
    rw [List.singleton_append,sat_cons,negative]
    by_cases hp : v d.proper
    · rcases e.branch with ⟨_,i,h⟩ | mass
      · exact Or.inr ⟨(d.sat+i.val,true),List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,
          (aux.miss i).mpr h⟩
      · simp [(aux.flag.mp hp)] at mass
    · exact Or.inl hp
  · apply all_flat
    intro i _
    apply all_map
    intro s hs
    have present := (present_iff s i).mpr (List.mem_filter.mp hs).2
    simp only [sat_cons,sat_nil,or_false,negative]
    by_cases hi : v (d.sat+i.val)
    · exact Or.inr fun hit => (aux.miss i).mp hi _ ((p.active s).mp hit) present
    · exact Or.inl hi

theorem chosen_sound (e : Evidence B r a w) (p : Primaries B r a w v)
    (aux : Aux d B r a w v) : All v (chosenRows d) := by
  apply all_append
  · apply all_one
    rw [List.singleton_append,sat_cons,positive]
    by_cases hp : v d.proper
    · exact Or.inl hp
    · have nonzero : ¬∀ S, w S = 0 := fun no => hp (aux.flag.mpr no)
      obtain ⟨S,ne⟩ := not_forall.mp nonzero
      have hit := lt_of_le_of_ne (e.law.nn S) (Ne.symm ne)
      obtain ⟨s,eq⟩ := ProfileAStateSupport.maskFace_surjective S
      rw [← eq] at hit
      have good := Trace414.WeakReal.listed B r a e.strong.toWitness.family s (e.occupied _ hit)
      exact Or.inr ⟨((Atom.chosen s).code,true),List.mem_map.mpr ⟨s,good,rfl⟩,
        (p.binds.chosen s).mpr hit⟩
  · apply all_flat
    intro s _ c hc
    change Sat v c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    by_cases hs : v (Atom.chosen s).code
    · have hit := (p.binds.chosen s).mp hs
      rcases hc with rfl | rfl
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr
          (Or.inl fun hp => hit.ne' (aux.flag.mp hp _))))
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr
          (Or.inl ((p.active s).mpr (e.occupied _ hit)))))
    · rcases hc with rfl | rfl <;> exact (sat_cons _ _).mpr (Or.inl hs)

theorem loss_sound (e : Evidence B r a w) (p : Primaries B r a w v) (aux : Aux d B r a w v)
    (pp : PrincipalGrowth.PrincipalPositive 6 (-B)) (i : Species) : All v (lossRows d i) := by
  apply all_append
  · apply all_flat
    intro s hs c hc
    change Sat v c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    by_cases hl : v (d.sat + 6 + slot i s)
    · have bad := (aux.loss i s hs).mp hl
      rcases hc with rfl | rfl
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr
          (Or.inl ((p.binds.chosen s).mpr bad.1))))
      · exact (sat_cons _ _).mpr (Or.inr ((sat_cons _ _).mpr
          (Or.inl ((p.binds.neg s i ((absent_iff s i).mp hs)).mpr bad.2))))
    · rcases hc with rfl | rfl <;> exact (sat_cons _ _).mpr (Or.inl hl)
  · apply all_map
    intro s hs
    simp only [List.cons_append,List.nil_append,sat_cons,negative]
    by_cases hit : v (Atom.chosen s).code
    · by_cases gain : v (flag s i true).code
      · have mass := (p.binds.chosen s).mp hit
        have rise := (p.binds.pos s i ((absent_iff s i).mp hs)).mp gain
        obtain ⟨T,pos,neg⟩ := SaturatedCompensation.exists_negative_of_positive_weighted_rate
          w (fun T => rate B r T i) e.law.nn (e.law.mean i) _ mass rise
        have absent : i ∉ T := fun h => neg.ne (formalRate_resident_of_principal B r pp T i h)
        obtain ⟨t,eq⟩ := ProfileAStateSupport.maskFace_surjective T
        rw [← eq] at pos neg absent
        have ht := (absent_iff t i).mpr absent
        exact Or.inr (Or.inr ⟨(d.sat + 6 + slot i t,true),List.mem_map.mpr ⟨t,ht,rfl⟩,
          (aux.loss i t ht).mpr ⟨pos,neg⟩⟩)
      · exact Or.inr (Or.inl gain)
    · exact Or.inl hit

theorem saturation_sound (e : Evidence B r a w) (p : Primaries B r a w v)
    (aux : Aux d B r a w v) (pp : PrincipalGrowth.PrincipalPositive 6 (-B)) :
    All v (saturation d) :=
  all_append (all_append (missing_sound d e p aux) (chosen_sound d e p aux))
    (all_flat _ _ fun i _ => loss_sound d e p aux pp i)

open Lean Elab Command in
run_cmd do
  for decl in #[``missing_sound,``chosen_sound,``loss_sound,``saturation_sound] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end
end Maths.SixSpeciesClassification.Hybrid.LastThree.Masks.Core
