import Maths.SixSpeciesClassification.FiveSupportFaces

/-! Exact threshold and slope identities in the terminal coefficient b.
The symbol j₀ is j+m, common to the resident equations on 49 and 50. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport

/-- The two affine coefficients are evaluated after multiplying by M.
Thus the threshold slack is b*M-DA, including zero at equality. -/
theorem terminal_affine (a b c d e f g h i j₀ k l : ℝ) :
    let I := i-j₀
    let P := 1+a*i
    let Q := 1+b*g
    let DA := P+k*h
    let DB := Q+k*h
    let M := h*j₀-g*P
    let W := j₀+k*g
    let R := DA-a*W
    let E := e*M+f*W
    let H := (1+d)*DA+e*M+f*W
    let J := DB+a*I*Q
    let K := (1+d)*DB-(e*h+f*Q)*I
    let z := c-1+l
    let loss := (c-1)*DA+a*l*W
    let Jb := 1+a*I
    let B := ((c-1)*i+l*j₀)*E+l*(1+d)*(W+k*M)
    let Y := z*H-loss*(1+d-f*I)
    M*J = h*j₀*R+(b*M-DA)*g*Jb ∧
    M*(z*H*DB-loss*K) = h*R*B+(b*M-DA)*g*Y ∧
    (c*i+l*j₀)*H-B = i*E+(1+d)*(c*i*DA+a*i*l*W) ∧
    (c*i+l*j₀)*H*Jb-j₀*Y+c*I*k*M*f =
      (1+d)*(c*i*DA*Jb+a*l*j₀*(I*DA+W))+
      e*M*(c*I*P+j₀+a*l*j₀*I)+f*(j₀*W+j₀*I*DA) := by
  intro I P Q DA DB M W R E H J K z loss Jb B Y
  constructor
  · dsimp [J,DB,Q,R,DA,M,W,Jb,I,P]; ring
  refine ⟨?_,?_,?_⟩
  · dsimp [z,H,E,loss,K,DB,Q,R,B,Y,Jb,I,M,W,DA,P]; ring
  · dsimp [H,B,E,M,W,DA,P]; ring
  · dsimp [Y,z,H,E,loss,Jb,M,W,DA,I,P]; ring

end Maths.SixSpeciesClassification.FiveSupportTransport
