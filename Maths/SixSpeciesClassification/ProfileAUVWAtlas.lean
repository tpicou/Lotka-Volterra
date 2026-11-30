import Maths.SixSpeciesClassification.ProfileAUVWRootChecks
import Maths.SixSpeciesClassification.ProfileAUVWBoundary

/-! Displayed support masks and strict growth entries for the 57 recorded roots
of the seven relatives. Each weak flag refers only to species 2 on support 35. -/
namespace Maths.SixSpeciesClassification.ProfileAUVWAtlas
open ProfileAUVWRootChecks ProfileAUVWMixtures ProfileAUVWRealization
open Maths.Counterexample ProfileACompactFlow Set MeasureTheory
noncomputable section
attribute [local instance 2000] Finset.decidableDforallFinset

def uw : List Root := [
  ⟨{39,44,46,53}, ![{46}, {44}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{39,45,53}, ![∅, {45}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{23,27,39,44,46,57}, ![{46}, {44}, {57}, {23}, {39}, {27}], false⟩,
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{23,27,39,45,57}, ![∅, {45}, {57}, {23}, {39}, {27}], false⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩]
def vw : List Root := [
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{23,27,39,44,46,57}, ![{46}, {44}, {57}, {23}, {39}, {27}], false⟩,
  ⟨{35,44,46,49,53,57}, ![{46}, {44}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{23,27,39,45,57}, ![∅, {45}, {57}, {23}, {39}, {27}], false⟩,
  ⟨{35,44,46,49,53,57}, ![{46}, {44}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{35,45,49,53,57}, ![∅, {45}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{35,45,49,53,57}, ![∅, {45}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{39,44,46,53}, ![{46}, {44}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{39,45,53}, ![∅, {45}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{35,44,46,49,53,57}, ![{46}, {44}, {49,57}, {53}, {35}, ∅], true⟩,
  ⟨{35,45,49,53,57}, ![∅, {45}, {49,57}, {53}, {35}, ∅], true⟩]
def uvw : List Root := [
  ⟨{35,44,46,49,53,57}, ![{46}, {44}, {49,57}, {53}, {35}, ∅], true⟩,
  ⟨{39,44,46,53}, ![{46}, {44}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{35,44,46,49,53,57}, ![{46}, {44}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{35,45,49,53,57}, ![∅, {45}, {49,57}, {53}, {35}, ∅], true⟩,
  ⟨{39,45,53}, ![∅, {45}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{23,27,39,44,46,57}, ![{46}, {44}, {57}, {23}, {39}, {27}], false⟩,
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{35,45,49,53,57}, ![∅, {45}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{35,45,49,53,57}, ![∅, {45}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{35,44,46,49,53,57}, ![{46}, {44}, {49,57}, {49,53}, {35}, ∅], true⟩,
  ⟨{35,44,46,51,57}, ![{46}, {44}, {51,57}, {51}, {35}, ∅], true⟩,
  ⟨{23,27,39,45,57}, ![∅, {45}, {57}, {23}, {39}, {27}], false⟩]

def w : List Root := [
  ⟨{39,44,46,53}, ![{46}, {44}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{39,45,53}, ![∅, {45}, ∅, {53}, {39}, ∅], false⟩,
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{23,27,39,44,46,57}, ![{46}, {44}, {57}, {23}, {39}, {27}], false⟩,
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{23,27,39,45,57}, ![∅, {45}, {57}, {23}, {39}, {27}], false⟩]

def u : List Root := [
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩]

def v : List Root := [
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩]

def uv : List Root := [
  ⟨{7,23,27,45,57}, ![∅, {45}, {57}, {23}, {7}, {27}], false⟩,
  ⟨{15,27,45,57}, ![∅, {45}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{15,27,44,46,57}, ![{46}, {44}, {57}, ∅, {15}, {27}], false⟩,
  ⟨{7,23,27,44,46,57}, ![{46}, {44}, {57}, {23}, {7}, {27}], false⟩]

def atlas : Relative → List Root
  | .uw => uw
  | .vw => vw
  | .uvw => uvw
  | .w => w
  | .u => u
  | .v => v
  | .uv => uv

def selections (r : Root) := r.vertices.powerset.erase ∅
def allPass (r : Root) : Bool :=
  @decide (∀ a ∈ selections r, accepts r a = true) Finset.decidableDforallFinset

/-- Eight families occur in uw. The three additional families with face 35
use only the weaker recorded growth requirements at face 49. The indices
below are in the scanner's zero-based root order. -/
def representatives : List Root := uw ++ [vw[12], vw[13], uvw[13]]

def subsumes (b r : Root) : Bool :=
  decide (r.vertices ⊆ b.vertices ∧ (∀ i, b.gains i ⊆ r.gains i) ∧
    (b.nonpositive35 = true → r.nonpositive35 = true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem representatives_checked : representatives.all allPass = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem represented (k : Relative) :
    (atlas k).all (fun r => representatives.any (fun b => subsumes b r)) = true := by
  cases k <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem counts : (uw.length, vw.length, uvw.length) = (8,14,15) ∧
    ((uw.map (fun r => (selections r).card)).sum,
     (vw.map (fun r => (selections r).card)).sum,
     (uvw.map (fun r => (selections r).card)).sum) = (256,538,569) ∧
    (representatives.length, (representatives.map (fun r => (selections r).card)).sum) =
      (11,381) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem remaining_counts : (w.length, u.length, v.length, uv.length) = (8,4,4,4) ∧
    ([w,u,v,uv].map (fun roots => (roots.map (fun r => (selections r).card)).sum)) =
      [256,140,140,140] := by decide

theorem excludes {p : ProfileAUVWExclusion.Parameters} (hp : ProfileAUVWExclusion.Positive p)
    (k : Relative) (r : Root) (hr : r ∈ atlas k) (L : Law p) (a : Selection)
    (active : ∀ s, s ∈ a ↔ 0 < L.w s) (nonempty : a.Nonempty) (sub : a ⊆ r.vertices)
    (gain : ∀ i, ∀ s ∈ a, s ∈ r.gains i → 0 < ProfileAUVWExclusion.growth p (L.x s) i)
    (weak : r.nonpositive35 = true → 35 ∈ a → ProfileAUVWExclusion.growth p (L.x 35) 2 ≤ 0)
    (sat : ∀ i, ∑ s, L.w s * ProfileAUVWExclusion.growth p (L.x s) i ≤ 0) : False := by
  obtain ⟨b,hb,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp (represented k) r hr)
  obtain ⟨vertices,gains,flag⟩ := of_decide_eq_true test
  have h := List.all_eq_true.mp representatives_checked b hb
  have selected : a ∈ selections b :=
    Finset.mem_erase.mpr ⟨nonempty.ne_empty,Finset.mem_powerset.mpr (sub.trans vertices)⟩
  exact accepted_excludes hp L b a active (fun i s hs h => gain i s hs (gains i h))
    (fun h => weak (flag h)) ((of_decide_eq_true h) a selected) sat

end
end Maths.SixSpeciesClassification.ProfileAUVWAtlas
