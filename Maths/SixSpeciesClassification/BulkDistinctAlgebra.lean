import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.BulkDistinct
open Parameters

theorem source_compensation_n (z : Parameters) :
    z.e*(z.A0n*z.F2n+z.A2n*z.F0n) =
    (z.e+z.b)*(z.F2n+z.A2n)*z.Q+
    (z.e*(z.a*z.c+z.n)+z.b*(z.d+z.c*z.m))*(z.F2n*z.S+z.A2n*z.q)+
    z.e*z.t*((z.f+z.g)*z.F2n-z.A2n)*z.Q := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem source_ratio_F_n (z : Parameters) :
    z.g*z.F2n-z.e*z.F3n =
    z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem source_ratio_E_n (z : Parameters) :
    z.g*z.E2n-z.e*z.E3n =
    z.P*(z.Q*(z.g+z.e*(1+z.f))+z.g*(z.d+z.c*z.m)*z.q) := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem A2_upper_identity (z : Parameters) :
    (z.e-1)*z.Q-z.A2n=(z.d+z.c*z.m)*z.S := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem A0_lower_identity (z : Parameters) :
    z.A0n-(1+z.b)*z.Q=(z.a*z.c+z.n)*z.S+z.t*(z.f+z.g)*z.Q := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem D2_source_identity (z : Parameters) :
    z.e*(1-z.K+z.l*(z.f+z.g))=z.D2n+(z.e-1+z.d0)*(1+z.l*z.g) := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem v0_source_identity (z : Parameters) :
    z.v0=1-z.K+z.l*(z.f+z.g)+z.l*z.f*(z.e-1) := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem B5_cone_identity (z : Parameters) :
    z.B5n= -z.v0+z.d*z.Zcone-z.l*z.f*z.m := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem formal_cone_identity (z : Parameters) :
    -z.v0+z.d0*z.Zcone=z.B5n+z.l*z.f*z.m+z.m*z.Zcone := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem D0_formal_identity (z : Parameters) :
    z.D0oldn-z.D0n=z.t*z.D3n := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem H50_actual_identity (z : Parameters) :
    z.H50actual-z.H50formal=z.g*(z.e-1)*z.C4n*z.t*z.D3n := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem insertion_zero_n (z : Parameters) :
    z.E0n=z.F0n := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem insertion_two_n (z : Parameters) :
    z.E2n=z.P*z.F2n+z.e*z.k*z.F0n := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem insertion_three_n (z : Parameters) :
    z.E3n=z.P*z.F3n+z.g*z.k*z.F0n := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

theorem insertion_ratio_n (z : Parameters) :
    z.F2n*z.E3n-z.F3n*z.E2n=z.k*z.F0n*(z.g*z.F2n-z.e*z.F3n) := by
  dsimp [a0,d0,K,P,Q,L,R,VD,T,S0,S,q,A1n,A3n,A4n,A0n,A2n,A5n,B2n,B3n,B4n,B0n,B1n,B5n,C0n,C2n,C5n,C3n,C4n,D2n,D3n,D5n,D0oldn,D0n,Li,Lj,D4n,Zsource,E0n,E1n,E4n,E5n,E2n,E3n,F1n,F4n,F5n,F0n,F2n,F3n,v0,zeta,omega,Zcone,H50formal,H50actual] <;> ring

end Maths.SixSpeciesClassification.BulkDistinct
