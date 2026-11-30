import Maths.SixSpeciesClassification.FiveSupportAffine

/-! A common threshold and slope argument for the two positive-input branches.
j₀ = j+m occurs in the terminal rows. The smaller j still occurs in D and
in the compensation for row 2. -/
namespace Maths.SixSpeciesClassification.FiveSupportTransport

private theorem slope_positive {L h j₀ H Jb Z α I P f ρ Xpos j c k M v G V Y g : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hj₀ : 0 < j₀) (hH : 0 < H) (hJb : 0 < Jb)
    (hj : 0 < j) (hZ : 0 < Z) (hα : 0 < α) (hI : 0 < I) (hP : 0 < P) (hf : 0 < f)
    (hρ : 0 < ρ) (hX : 0 < Xpos)
    (gain : L*((P+j*f)*Z*(h-g)+ρ*h*α*v) < h*j₀*G*V)
    (compare : h*α*I ≤ (h-g)*Jb) (remainder : 0 < j*Z*H-ρ*c*k*M)
    (idX : v*H*Jb-j₀*Y+c*I*k*M*f = Xpos) :
    0 < G*H*V*Jb-α*L*ρ*Y := by
  have hEx := sub_pos.mpr gain
  have hJ := sub_nonneg.mpr compare
  have hD : 0 ≤ (P+j*f)*Z := by
    exact mul_nonneg (by positivity) hZ.le
  apply (mul_pos_iff_of_pos_left (mul_pos hh hj₀)).mp
  calc
    0 < (h*j₀*G*V-L*((P+j*f)*Z*(h-g)+ρ*h*α*v))*H*Jb +
        L*((P+j*f)*Z)*H*((h-g)*Jb-h*α*I) +
        L*h*α*(I*(P*Z*H+f*(j*Z*H-ρ*c*k*M))+ρ*Xpos) :=
      add_pos_of_nonneg_of_pos
        (add_nonneg (mul_pos (mul_pos hEx hH) hJb).le (mul_nonneg (mul_nonneg (mul_nonneg hL.le hD) hH.le) hJ))
        (mul_pos (mul_pos (mul_pos hL hh) hα)
          (add_pos (mul_pos hI (add_pos (mul_pos (mul_pos hP hZ) hH) (mul_pos hf remainder))) (mul_pos hρ hX)))
    _ = _ := by linear_combination -(L*ρ*h*α)*idX

private theorem finish_terminal {L h j₀ H Jb Z α D G V Y g R M J F ρ loss z DB K v B Bpos b DA : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hj₀ : 0 < j₀) (hH : 0 < H) (hZ : 0 < Z)
    (hα : 0 < α) (hD : 0 < D) (hρ : 0 < ρ) (hBpos : 0 < Bpos)
    (hR : 0 < R) (hM : 0 < M) (hg : 0 < g) (hJ : 0 < J) (hdiff : 0 < h-g)
    (threshold : DA ≤ b*M) (hρF : ρ = -F)
    (gain : L*(D*Z*(h-g)+ρ*h*α*v) < h*j₀*G*V)
    (baseId : v*H-B = Bpos) (affJ : M*J = h*j₀*R+(b*M-DA)*g*Jb)
    (affB : M*(z*H*DB-loss*K) = h*R*B+(b*M-DA)*g*Y)
    (slopePos : 0 < G*H*V*Jb-α*L*ρ*Y) (diff : 0 ≤ v*J-j₀*z*DB) :
    0 < G*H*J*V+α*L*F*(z*DB*H-max loss 0*K) := by
  by_cases pos49 : 0 ≤ loss
  · rw [max_eq_left pos49]
    let base := j₀*G*H*V-α*L*ρ*B
    let slope := G*H*V*Jb-α*L*ρ*Y
    let excess := h*j₀*G*V-L*(D*Z*(h-g)+ρ*h*α*v)
    have hex : 0 < excess := sub_pos.mpr gain
    have basePos : 0 < base := by
      have hbase : 0 < h*base := by
        calc
          0 < excess*H + L*(D*Z*(h-g)*H+ρ*h*α*Bpos) := add_pos (mul_pos hex hH)
            (mul_pos hL (add_pos (mul_pos (mul_pos (mul_pos hD hZ) hdiff) hH)
              (mul_pos (mul_pos (mul_pos hρ hh) hα) hBpos)))
          _ = _ := by
            dsimp only [excess,base]
            linear_combination -(L*ρ*h*α)*baseId
      exact (mul_pos_iff_of_pos_left hh).mp hbase
    have affine : M*(G*H*J*V+α*L*F*(z*DB*H-loss*K)) =
        h*R*base+(b*M-DA)*g*slope := by
      dsimp only [base,slope]
      rw [hρF]
      linear_combination G*H*V*affJ + α*L*F*affB
    have pos : 0 < h*R*base+(b*M-DA)*g*slope :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos hh hR) basePos)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr threshold) hg.le) slopePos.le)
    exact (mul_pos_iff_of_pos_left hM).mp (affine.trans_gt pos)
  · rw [max_eq_right (le_of_not_ge pos49),zero_mul,sub_zero]
    have scaled : 0 < h*j₀*(G*J*V-α*L*ρ*z*DB) := by
      have hgain := sub_pos.mpr gain
      calc
        0 < (h*j₀*G*V-L*(D*Z*(h-g)+ρ*h*α*v))*J +
            L*D*Z*(h-g)*J+L*ρ*h*α*(v*J-j₀*z*DB) :=
          add_pos_of_pos_of_nonneg (add_pos (mul_pos hgain hJ)
            (mul_pos (mul_pos (mul_pos (mul_pos hL hD) hZ) hdiff) hJ))
            (mul_nonneg (mul_pos (mul_pos (mul_pos hL hρ) hh) hα).le diff)
        _ = _ := by ring
    have positive := (mul_pos_iff_of_pos_left (mul_pos hh hj₀)).mp scaled
    rw [hρF] at positive
    linarith only [mul_pos hH positive]

set_option maxHeartbeats 1200000 in
theorem terminal_gap_positive (a b c d e f g h i j k l m L V : ℝ)
    (ha : 1 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 ≤ l) (hm : 0 ≤ m) (branch : l*m = 0) (hL : 0 < L) :
    let j₀ := j+m
    let I := i-j₀
    let P := 1+a*i
    let Q := 1+b*g
    let D := P+j*f
    let DA := P+k*h
    let DB := Q+k*h
    let M := h*j₀-g*P
    let W := j₀+k*g
    let R := DA-a*W
    let C := j*(d-e)-k-m
    let G := D+c*((d-e)*P+f*(k+m))+a*l*C
    let F := D*(1-g)-h*C
    let H := (1+d)*DA+e*M+f*W
    let J := DB+a*I*Q
    let K := (1+d)*DB-(e*h+f*Q)*I
    let z := c-1+l
    let loss := (c-1)*DA+a*l*W
    let A := c*P+a*j*l
    let Z := h*(j+c*(k+m))+(1-g)*A
    0 < I → 0 < M → 0 < R → DA ≤ b*M → 0 < G → F < 0 →
    0 < z → L*(h-g) < V → 0 < Z-c*M →
    0 < G*H*J*V+(a-1)*L*F*(z*DB*H-max loss 0*K) := by
  intro j₀ I P Q D DA DB M W R C G F H J K z loss A Z hI hM hR threshold hG hF hz hV hZM
  let α := a-1
  let ρ := -F
  let B := ((c-1)*i+l*j₀)*(e*M+f*W)+l*(1+d)*(W+k*M)
  let Y := z*H-loss*(1+d-f*I)
  let Jb := 1+a*I
  let Bpos := i*(e*M+f*W)+(1+d)*(c*i*DA+a*i*l*W)
  let Xpos := (1+d)*(c*i*DA*Jb+a*l*j₀*(I*DA+W))+
    e*M*(c*I*P+j₀+a*l*j₀*I)+f*(j₀*W+j₀*I*DA)
  let v := c*i+l*j₀
  have hα : 0 < α := sub_pos.mpr ha
  have ha' : 0 < a := zero_lt_one.trans ha
  have hρ : 0 < ρ := neg_pos.mpr hF
  have hj₀ : 0 < j₀ := add_pos_of_pos_of_nonneg hj hm
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hDA : 0 < DA := by dsimp [DA]; positivity
  have hDB : 0 < DB := by dsimp [DB]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJb : 0 < Jb := by dsimp [Jb]; positivity
  have hZ : 0 < Z := by linarith only [hZM,mul_pos hc hM]
  have hBpos : 0 < Bpos := by dsimp [Bpos]; positivity
  have hXpos : 0 < Xpos := by dsimp [Xpos]; positivity
  have hag : 0 < h-a*g := by
    have iden : j₀*(h-a*g) = M+g*Jb := by dsimp [M,Jb,P,I]; ring
    by_contra! Hn
    linarith only [iden,add_pos hM (mul_pos hg hJb),mul_nonpos_of_nonneg_of_nonpos hj₀.le Hn]
  have hdiff : 0 < h-g := by linarith only [mul_pos (sub_pos.mpr ha) hg, hag]
  have lj : l*j₀ = l*j := by dsimp [j₀]; rw [mul_add,branch,add_zero]
  have Acmp : h*α*v ≤ A*(h-g) := by
    have iden : A*(h-g)-h*α*v = c*(h*(1+I)+M)+j*l*(h-a*g) := by
      dsimp [v]; rw [lj]; dsimp [A,α,P,I,M,j₀]
      ring
    linarith only [iden,(show 0 ≤ c*(h*(1+I)+M)+j*l*(h-a*g) by positivity)]
  have Jcmp : h*α*I ≤ (h-g)*Jb := by
    have iden : (h-g)*Jb-h*α*I = (h-a*g)*(1+I)+g*α := by dsimp [Jb,α]; ring
    linarith only [iden,(show 0 < (h-a*g)*(1+I)+g*α by positivity)]
  have comp : D*Z+ρ*A ≤ h*j₀*G := by
    have eqn : h*j*G = D*Z+ρ*A := by dsimp [G,ρ,F,A,Z,C,D]; ring
    dsimp only [j₀]
    linarith only [eqn,mul_nonneg (mul_nonneg hh.le hm) hG.le]
  -- A lower bound on G V common to the threshold, its slope, and the
  -- branch where the nonpositive loss at 49 is discarded.
  have gain : L*(D*Z*(h-g)+ρ*h*α*v) < h*j₀*G*V := by
    calc
      _ ≤ L*((D*Z+ρ*A)*(h-g)) := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        linarith only [mul_le_mul_of_nonneg_left Acmp hρ.le]
      _ ≤ h*j₀*G*(L*(h-g)) := by
        linarith only [mul_le_mul_of_nonneg_right comp (mul_nonneg hL.le hdiff.le)]
      _ < _ := mul_lt_mul_of_pos_left hV (by positivity)
  obtain ⟨affJ,affB,baseId,slopeId⟩ := terminal_affine a b c d e f g h i j₀ k l
  change M*J = h*j₀*R+(b*M-DA)*g*Jb at affJ
  change M*(z*H*DB-loss*K) = h*R*B+(b*M-DA)*g*Y at affB
  change v*H-B = Bpos at baseId
  change v*H*Jb-j₀*Y+c*I*k*M*f = Xpos at slopeId
  have remainder : 0 < j*Z*H-ρ*c*k*M := by
    calc
      0 < j*d*(Z*P+k*h*(Z-c*M))+j*e*M*(Z+c*k*h)+
          j*f*(j₀*Z+k*g*(Z-c*M)+c*k*M)+
          j*Z*P+k*h*j*(Z-c*M)+c*k*M*(M+h*k+P) := by positivity
      _ = _ := by dsimp [ρ,F,H,C,W,M,DA,D,j₀]; ring
  have slopePos := slope_positive hL hh hj₀ hH hJb hj hZ hα hI hP hf hρ hXpos
    gain Jcmp remainder slopeId
  have hjdb : 0 ≤ J-DB := by dsimp [J]; linarith only [mul_pos (mul_pos ha' hI) hQ]
  have diff : 0 ≤ v*J-j₀*z*DB := by
    calc
      0 ≤ (c*I+j₀)*J+j₀*z*(J-DB) :=
        add_nonneg (mul_nonneg (add_pos (mul_pos hc hI) hj₀).le hJ.le)
          (mul_nonneg (mul_pos hj₀ hz).le hjdb)
      _ = _ := by dsimp only [v,z,I]; ring
  exact finish_terminal hL hh hj₀ hH hZ hα hD hρ hBpos hR hM hg hJ hdiff threshold rfl
    gain baseId affJ affB slopePos diff

end Maths.SixSpeciesClassification.FiveSupportTransport
