import Maths.SixSpeciesClassification.BulkDistinctDefinitions

/-! Resident identities derived from the literal face equations. -/
namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem coordinate26_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*x 1=z.A1n := by
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz2,hz5] at h1 h3 h4
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination -1 * h1 + (-1 * z.c * z.j) * h3 + (-1 * z.c) * h4

theorem coordinate26_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*x 3=z.A3n := by
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz2,hz5] at h1 h3 h4
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 + (-1 * z.c * z.h)) * h3

theorem coordinate26_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*x 4=z.A4n := by
  have h1 := hx.resident 1 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz2,hz5] at h1 h3 h4
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination z.h * h1 + (-1 * z.j) * h3 + -1 * h4

theorem growth26_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*growth z x 0=z.A0n := by
  have h1 := coordinate26_1 hx
  have h3 := coordinate26_3 hx
  have h4 := coordinate26_4 hx
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz2,hz5]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.a * h1 + z.t * h3 + z.n * h4

theorem growth26_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*growth z x 1=0 := by
  rw [hx.resident 1 (by decide)]
  ring

theorem growth26_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*growth z x 2=-z.A2n := by
  have h1 := coordinate26_1 hx
  have h3 := coordinate26_3 hx
  have h4 := coordinate26_4 hx
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz2,hz5]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.m * h1 + z.d * h4

theorem growth26_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*growth z x 3=0 := by
  rw [hx.resident 3 (by decide)]
  ring

theorem growth26_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*growth z x 4=0 := by
  rw [hx.resident 4 (by decide)]
  ring

theorem growth26_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 26 x) : z.Q*growth z x 5=z.A5n := by
  have h1 := coordinate26_1 hx
  have h3 := coordinate26_3 hx
  have h4 := coordinate26_4 hx
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz2,hz5]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.p * h1 + z.l * h3

theorem coordinate28_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*x 2=z.B2n := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz1,hz5] at h2 h3 h4
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination -1 * h2 + (-1 * z.d * z.j) * h3 + (-1 * z.d) * h4

theorem coordinate28_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*x 3=z.B3n := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz1,hz5] at h2 h3 h4
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination z.f * h2 + (-1 + (-1 * z.d * z.i)) * h3 + (z.d * z.f) * h4

theorem coordinate28_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*x 4=z.B4n := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h4 := hx.resident 4 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz1,hz5] at h2 h3 h4
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (z.i + (z.f * z.j)) * h2 + (-1 * z.j) * h3 + -1 * h4

theorem growth28_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*growth z x 0=z.B0n := by
  have h2 := coordinate28_2 hx
  have h3 := coordinate28_3 hx
  have h4 := coordinate28_4 hx
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz1,hz5]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.t * h3 + z.n * h4

theorem growth28_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*growth z x 1=z.B1n := by
  have h2 := coordinate28_2 hx
  have h3 := coordinate28_3 hx
  have h4 := coordinate28_4 hx
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz1,hz5]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.c * h4

theorem growth28_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*growth z x 2=0 := by
  rw [hx.resident 2 (by decide)]
  ring

theorem growth28_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*growth z x 3=0 := by
  rw [hx.resident 3 (by decide)]
  ring

theorem growth28_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*growth z x 4=0 := by
  rw [hx.resident 4 (by decide)]
  ring

theorem growth28_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 28 x) : z.R*growth z x 5=-z.B5n := by
  have h2 := coordinate28_2 hx
  have h3 := coordinate28_3 hx
  have h4 := coordinate28_4 hx
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz5 := hx.absent 5 (by decide)
  simp [growth,hz0,hz1,hz5]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.l * h3

theorem coordinate37_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*x 0=z.C0n := by
  have h0 := hx.resident 0 (by decide)
  have h2 := hx.resident 2 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz3,hz4] at h0 h2 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination -1 * h0 + z.b * h5

theorem coordinate37_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*x 2=z.C2n := by
  have h0 := hx.resident 0 (by decide)
  have h2 := hx.resident 2 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz3,hz4] at h0 h2 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 * z.e * z.k) * h0 + (-1 + (-1 * z.b * z.k)) * h2 + (-1 * z.e) * h5

theorem coordinate37_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*x 5=z.C5n := by
  have h0 := hx.resident 0 (by decide)
  have h2 := hx.resident 2 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz3,hz4] at h0 h2 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 * z.k) * h0 + -1 * h5

theorem growth37_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*growth z x 0=0 := by
  rw [hx.resident 0 (by decide)]
  ring

theorem growth37_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*growth z x 1=-(z.c-1)*z.P := by
  have h0 := coordinate37_0 hx
  have h2 := coordinate37_2 hx
  have h5 := coordinate37_5 hx
  have hz1 := hx.absent 1 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz3,hz4]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  ring

theorem growth37_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*growth z x 2=0 := by
  rw [hx.resident 2 (by decide)]
  ring

theorem growth37_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*growth z x 3=z.C3n := by
  have h0 := coordinate37_0 hx
  have h2 := coordinate37_2 hx
  have h5 := coordinate37_5 hx
  have hz1 := hx.absent 1 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz3,hz4]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination (-1 * z.f) * h2 + (-1 * z.g) * h5

theorem growth37_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*growth z x 4=-z.C4n := by
  have h0 := coordinate37_0 hx
  have h2 := coordinate37_2 hx
  have h5 := coordinate37_5 hx
  have hz1 := hx.absent 1 (by decide)
  have hz3 := hx.absent 3 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz1,hz3,hz4]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination (-1 * z.i) * h2

theorem growth37_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 37 x) : z.P*growth z x 5=0 := by
  rw [hx.resident 5 (by decide)]
  ring

theorem coordinate44_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*x 2=z.D2n := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz0,hz1,hz4] at h2 h3 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 + (-1 * z.g * z.l)) * h2 + (-1 * z.e * z.l) * h3 + (-1 * z.e) * h5

theorem coordinate44_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*x 3=z.D3n := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz0,hz1,hz4] at h2 h3 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination z.f * h2 + -1 * h3 + (z.g + (z.e * z.f)) * h5

theorem coordinate44_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*x 5=z.D5n := by
  have h2 := hx.resident 2 (by decide)
  have h3 := hx.resident 3 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz0,hz1,hz4] at h2 h3 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (z.f * z.l) * h2 + (-1 * z.l) * h3 + -1 * h5

theorem growth44_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*growth z x 0=-z.D0n := by
  have h2 := coordinate44_2 hx
  have h3 := coordinate44_3 hx
  have h5 := coordinate44_5 hx
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz0,hz1,hz4]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.t * h3 + (-1 * z.b) * h5

theorem growth44_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*growth z x 1=-(z.c-1)*z.VD := by
  have h2 := coordinate44_2 hx
  have h3 := coordinate44_3 hx
  have h5 := coordinate44_5 hx
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz0,hz1,hz4]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  ring

theorem growth44_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*growth z x 2=0 := by
  rw [hx.resident 2 (by decide)]
  ring

theorem growth44_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*growth z x 3=0 := by
  rw [hx.resident 3 (by decide)]
  ring

theorem growth44_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*growth z x 4=z.D4n := by
  have h2 := coordinate44_2 hx
  have h3 := coordinate44_3 hx
  have h5 := coordinate44_5 hx
  have hz0 := hx.absent 0 (by decide)
  have hz1 := hx.absent 1 (by decide)
  have hz4 := hx.absent 4 (by decide)
  simp [growth,hz0,hz1,hz4]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination (-1 * z.i) * h2 + z.j * h3

theorem growth44_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 44 x) : z.VD*growth z x 5=0 := by
  rw [hx.resident 5 (by decide)]
  ring

theorem coordinate50_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*x 1=z.F1n := by
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz0,hz2,hz3] at h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination -1 * h1 + (-1 * z.c) * h4

theorem coordinate50_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*x 4=z.F4n := by
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz0,hz2,hz3] at h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination z.h * h1 + -1 * h4

theorem coordinate50_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*x 5=z.F5n := by
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz0,hz2,hz3] at h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 * z.p) * h1 + (-1 * z.c * z.p) * h4 + (-1 + (-1 * z.c * z.h)) * h5

theorem growth50_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*growth z x 0=z.F0n := by
  have h1 := coordinate50_1 hx
  have h4 := coordinate50_4 hx
  have h5 := coordinate50_5 hx
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz0,hz2,hz3]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.a * h1 + z.n * h4 + (-1 * z.b) * h5

theorem growth50_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*growth z x 1=0 := by
  rw [hx.resident 1 (by decide)]
  ring

theorem growth50_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*growth z x 2=z.F2n := by
  have h1 := coordinate50_1 hx
  have h4 := coordinate50_4 hx
  have h5 := coordinate50_5 hx
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz0,hz2,hz3]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.m * h1 + z.d * h4 + z.e * h5

theorem growth50_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*growth z x 3=-z.F3n := by
  have h1 := coordinate50_1 hx
  have h4 := coordinate50_4 hx
  have h5 := coordinate50_5 hx
  have hz0 := hx.absent 0 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz0,hz2,hz3]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination (-1 * z.g) * h5

theorem growth50_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*growth z x 4=0 := by
  rw [hx.resident 4 (by decide)]
  ring

theorem growth50_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 50 x) : z.Q*growth z x 5=0 := by
  rw [hx.resident 5 (by decide)]
  ring

theorem coordinate51_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*x 0=z.E0n := by
  have h0 := hx.resident 0 (by decide)
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz2,hz3] at h0 h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 + (-1 * z.c * z.h)) * h0 + ((-1 * z.a) + (z.b * z.p) + (z.h * z.n)) * h1 + ((-1 * z.n) + (-1 * z.a * z.c) + (z.b * z.c * z.p)) * h4 + (z.b + (z.b * z.c * z.h)) * h5

theorem coordinate51_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*x 1=z.E1n := by
  have h0 := hx.resident 0 (by decide)
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz2,hz3] at h0 h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (-1 + (-1 * z.b * z.k)) * h1 + ((-1 * z.c) + (-1 * z.b * z.c * z.k)) * h4

theorem coordinate51_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*x 4=z.E4n := by
  have h0 := hx.resident 0 (by decide)
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz2,hz3] at h0 h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination (z.h + (z.b * z.h * z.k)) * h1 + (-1 + (-1 * z.b * z.k)) * h4

theorem coordinate51_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*x 5=z.E5n := by
  have h0 := hx.resident 0 (by decide)
  have h1 := hx.resident 1 (by decide)
  have h4 := hx.resident 4 (by decide)
  have h5 := hx.resident 5 (by decide)
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz2,hz3] at h0 h1 h4 h5
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual]
  linear_combination ((-1 * z.k) + (-1 * z.c * z.h * z.k)) * h0 + ((-1 * z.p) + (-1 * z.a * z.k) + (z.h * z.k * z.n)) * h1 + ((-1 * z.c * z.p) + (-1 * z.k * z.n) + (-1 * z.a * z.c * z.k)) * h4 + (-1 + (-1 * z.c * z.h)) * h5

theorem growth51_0 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*growth z x 0=0 := by
  rw [hx.resident 0 (by decide)]
  ring

theorem growth51_1 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*growth z x 1=0 := by
  rw [hx.resident 1 (by decide)]
  ring

theorem growth51_2 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*growth z x 2=z.E2n := by
  have h0 := coordinate51_0 hx
  have h1 := coordinate51_1 hx
  have h4 := coordinate51_4 hx
  have h5 := coordinate51_5 hx
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz2,hz3]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination z.m * h1 + z.d * h4 + z.e * h5

theorem growth51_3 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*growth z x 3=-z.E3n := by
  have h0 := coordinate51_0 hx
  have h1 := coordinate51_1 hx
  have h4 := coordinate51_4 hx
  have h5 := coordinate51_5 hx
  have hz2 := hx.absent 2 (by decide)
  have hz3 := hx.absent 3 (by decide)
  simp [growth,hz2,hz3]
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] at *
  linear_combination (-1 * z.g) * h5

theorem growth51_4 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*growth z x 4=0 := by
  rw [hx.resident 4 (by decide)]
  ring

theorem growth51_5 {z : Parameters} {x : State}
    (hx : FacePhysical z 51 x) : (z.P*z.Q)*growth z x 5=0 := by
  rw [hx.resident 5 (by decide)]
  ring

end Maths.SixSpeciesClassification.BulkDistinct
