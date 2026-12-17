import Maths.SixSpeciesClassification.CondensedGroupPlan

namespace Maths.SixSpeciesClassification.CondensedReturns

abbrev RingKey := (Nat × Nat) × Nat × Nat

def Grouping.key (e : Entry) : Grouping → RingKey
  | .triangle p => (e.key,3,p.cycle)
  | .quadrangle p => (e.key,4,p.cycle)

def groupCheck (es : List Entry) (gs : List (List Grouping)) (qs : List RingKey) : Bool :=
  es.length == gs.length && (es.zip gs).all fun (e,l) =>
    coveredBy e l && l.all (fun p => qs.contains (p.key e))

theorem plan_for_record {es : List Entry} {gs : List (List Grouping)} {qs : List RingKey}
    (ok : groupCheck es gs qs = true) {e : Entry} (he : e ∈ es)
    {d : Record} (hd : d ∈ e.records) :
    ∃ p, Grouping.valid d p = true ∧ p.key e ∈ qs := by
  obtain ⟨len,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
  have hj : i < gs.length := by rwa [← eq_of_beq len]
  have mem : (es[i],gs[i]) ∈ es.zip gs :=
    List.mem_iff_getElem.mpr ⟨i,by simp [List.length_zip,hi,hj],by simp⟩
  obtain ⟨covered,found⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ mem)
  obtain ⟨p,hp,valid⟩ := grouped_of_covered covered hd
  exact ⟨p,valid,List.contains_iff_mem.mp (List.all_eq_true.mp found p hp)⟩

end Maths.SixSpeciesClassification.CondensedReturns
