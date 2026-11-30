import Maths.SixSpeciesClassification.BulkDistinctResidents

/-! Resident identities for the source face `27 = {0,1,3,4}` of the bulk distinct matrix.
Rows 1, 3 and 4 do not involve species 0, so the coordinates 1, 3, 4 are those of face 26;
row 0 then gives `Q*x0 = A0n`, and row 5 gains `k*x0`. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem coordinate27_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : z.Q*x 1=z.A1n := by
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz2,hz5] at h1 h3 h4
  dsimp [Q,S,A1n]
  linear_combination -1 * h1 + (-1 * z.c * z.j) * h3 + (-1 * z.c) * h4

theorem coordinate27_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : z.Q*x 3=z.A3n := by
  have h3 := hx.resident 3 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz2,hz5] at h3
  dsimp [Q,A3n]
  linear_combination (-1 + (-1 * z.c * z.h)) * h3

theorem coordinate27_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : z.Q*x 4=z.A4n := by
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz2,hz5] at h1 h3 h4
  dsimp [Q,S,A4n]
  linear_combination z.h * h1 + (-1 * z.j) * h3 + -1 * h4

theorem coordinate27_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : z.Q*x 0=z.A0n := by
  have h1 := coordinate27_1 hx
  have h3 := coordinate27_3 hx
  have h4 := coordinate27_4 hx
  have h0 := hx.resident 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz2,hz5] at h0
  dsimp [Q,S,A1n,A3n,A4n,A0n] at *
  linear_combination z.a * h1 + z.t * h3 + z.n * h4 - (1 + z.c * z.h) * h0

theorem growth27_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : growth z x 0=0 := hx.resident 0 (by decide)
theorem growth27_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : growth z x 1=0 := hx.resident 1 (by decide)
theorem growth27_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : growth z x 3=0 := hx.resident 3 (by decide)
theorem growth27_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : growth z x 4=0 := hx.resident 4 (by decide)

theorem growth27_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : z.Q*growth z x 2=-z.A2n := by
  have h1 := coordinate27_1 hx
  have h4 := coordinate27_4 hx
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz2,hz5]
  dsimp [Q,S,A1n,A4n,A2n] at *
  linear_combination z.m * h1 + z.d * h4

theorem growth27_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 27 x) : z.Q*growth z x 5=z.A5n+z.k*z.A0n := by
  have h0 := coordinate27_0 hx
  have h1 := coordinate27_1 hx
  have h3 := coordinate27_3 hx
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz2,hz5]
  dsimp [Q,S,A1n,A3n,A0n,A5n] at *
  linear_combination z.p * h1 + z.l * h3 + z.k * h0

end Maths.SixSpeciesClassification.BulkDistinct
