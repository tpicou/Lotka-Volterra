# Universal five-support exclusion for 6a1918a10:601008a00

This proves a local, guarded mixture exclusion for the canonical selector
(12,28,42,49,50). Full-class completion additionally requires fresh root
enumeration and exclusion of every other selector. No fixed-matrix experiment
is used in this proof.

Swap species 1 and 2 to use the old coordinates below. The selected supports
become (12,28,41,49,50), where supports are binary masks. Assume a positive
full equilibrium and positive resident equilibria on these five supports.
The four strict growth guards and one weak guard are
\[
 \lambda_1(50)>0,\quad\lambda_3(41)>0,\quad
 \lambda_4(49)>0,\quad\lambda_6(28)>0,\qquad
 \lambda_2(49)\le0.                                      \tag{1}
\]
There is no positive weight on each selected support whose coordinatewise
mean growth is nonpositive. The boundary in the weak guard is included.

## Normalization and exact faces

Divide each coordinate by the corresponding positive full equilibrium
coordinate, and each growth row by its positive self-limitation magnitude.
This preserves supports, signs, and saturation. It is an algebraic
normalization; no common time change is asserted. The full equilibrium is
one, all twelve parameters are positive, and
\[
 B=\begin{pmatrix}
 -1&0&0&0&0&a\\
 0&-1&0&0&-b&0\\
 0&0&-1&c&0&0\\
 -m&0&-d&-1&0&-f\\
 0&g&\ell&0&-1&-h\\
 -i&0&0&j&k&-1
 \end{pmatrix},\qquad r=-B\mathbf1.
\]
Thus the extra negative input enters row 4, and the positive input into row 5
comes from species 3. Define
\[
\begin{gathered}
 P=1+ai,\quad Q=1+bg,\quad T=1+cd,\quad v=f+am,\quad
 D=P+jv,\quad D_A=P+kh,\quad D_B=Q+kh,\\
 S=g+\ell,\quad I=i-j,\quad W=j+kS,\quad M=hj-SP,\quad
 Z=IQ-k\ell,\quad R_1=D_A-aW,\\
 R=T(1-g+h)+\ell c(f+m),\\
 U=T(1+i-k)+j(f+m),\quad V=U+kR,\\
 F=D(1-S)+h(k-jd),\quad G=TP+v(j+ck),\\
 H=(1+d)D_A+vW,\quad J=D_B+aZ,\quad
 K=(1+d+m)D_B-fZ.
\end{gathered}
\]
The following numerators are divided by the indicated determinant; omitted
coordinates are zero.

| Support | Determinant | Resident numerators |
|---|---|---|
|12|T|x3:T+c(f+m), x4:T+f+m|
|28|T|x3:T+c(f+m), x4:T+f+m, x5:R|
|41|D|x1:D+a(jd-k), x4:D+dP+vk, x6:D+jd-k|
|49|D_A|x1:R_1, x5:D_A+M, x6:D_A-W|
|50|D_B|x2:D_B+b(ell+hI), x5:D_B-ell-hI, x6:D_B+Z|

All five determinants have strictly positive coefficients. The nonresident
growth numerators, with the same denominators, are

| Support | Row1 | Row2 | Row3 | Row4 | Row5 | Row6 |
|---|---|---|---|---|---|---|
|12|(1-a)T|(1+b)T|0|0|R|U|
|28|(1-a)T|(1+b)T-bR|0|0|0|V|
|41|0|(1+b)D|G|0|F|0|
|49|0|D_A-bM|(1-c)D_A|H|0|0|
|50|J|0|(1-c)D_B|K|0|0|

The verifier checks every resident equation and growth entry directly.

## The necessary gap and positive coordinates

Suppose a positive saturated mixture exists. Its five weights can be scaled
to (1,t_0,v_0,s_0,z_0). Feasibility at 28 gives R>0. The guards give
J,G,H,V>0, and saturation in rows 1,3,4,5,6 forces
\[
 a>1,\quad c>1,\quad K<0,\quad F<0,\quad U<0.             \tag{2}
\]
Write A=a-1 and C=c-1 when convenient. Rows 6,5,1,4 imply
\[
 t_0\le-U/V,\quad v_0\ge RD/(T(-F)),\quad
 z_0\le A D_B(1+t_0)/J,\quad
 s_0\le(-K)D_Az_0/(HD_B).
\]
Combining these with row 3 and using V-U=kR yields
\[
 N=GHJV+CA(H D_B-KD_A)kT F\le0.                         \tag{3}
\]
Only positive denominators were cleared.

The low guard implies M>0 and b>=D_A/M. Feasibility at 49 gives R_1>0;
feasibility at 50 gives D_B+Z>0. From K<0 we obtain Z>0, hence I>0.
Introduce
\[
 p=(f+m)/T>0,\quad w=m/(f+m)\in(0,1),\quad
 t=1+Aw>1,\quad u=k-1-i-jp=-U/T>0.
\]
Then f=Tp(1-w), m=Tpw, v=Tpt and k=1+i+jp+u>j.
Moreover
\[
 P-j=1+Aj+aI>0,\quad
 j(h-S)=M+S(P-j)>0.
\]
Put
\[
\begin{aligned}
 G_a&=P+pt(j+ck),&
 V_a&=1+i+jp+k(h-g+\ell cp),\\
 H_a&=D_A/c+ptW,&
 K_a&=D_B/c+pwD_B-p(1-w)Z,\\
 L_a&=H_aD_B-K_aD_A,&
 \rho_a&=h/c-pt(1-S),\\
 F_c&=P(1-S)+h(k+j/c).
\end{aligned}
\]
Exact substitution gives
\[
 G=TG_a,\quad V=TV_a,\quad
 H=CD_A/c+TH_a,\quad K=CD_B/c+TK_a,\quad
 F=F_c-Tj\rho_a.
\]
Here
\[
 F_c=P+M+h(k-j+j/c)>0.
\]
Consequently K_a<0, L_a>0, rho_a>0. Equation (3) becomes
\[
 N=T^2(N_0+TN_1),
\]
where
\[
 N_0=G_aJV_aCD_A/c+CAkL_aF_c>0,\qquad
 N_1=G_aJV_aH_a-CAkj\rho_aL_a.                         \tag{4}
\]
Thus the hypothetical mixture requires N_1<0. We prove N_1>0 by two exact
comparisons and an affine inequality.

## First comparison: remove the negative input m

The comparison keeps p fixed; it therefore replaces the original f by f+m
when setting m to zero. It is a comparison of algebraic expressions, with
no assertion that its face 41 is physically feasible. Define
\[
\begin{gathered}
 G_m=P+p(j+ck),\quad H_m=D_A/c+pW,\quad K_m=D_B/c-pZ,\\
 L_m=H_mD_B-K_mD_A=p(WD_B+ZD_A),\quad
 \rho_m=h/c-p(1-S),\\
 N_{1m}=G_mJV_aH_m-CAkj\rho_mL_m.
\end{gathered}
\]
The exact identities
\[
\begin{aligned}
 t\rho_m&=\rho_a+(t-1)h/c,\\
 K_a-K_m&=pw(D_B+Z),\\
 L_a&=(1-w)L_m-pwR_1D_B,\\
 H_a-H_m&=p(t-1)W
\end{aligned}
\]
show rho_m>0, K_m<K_a<0, L_m>0 and L_m>L_a.
For the remaining ratio comparison, set
\[
 Z_c=h(j+ck)+cP(1-S)
     =h[j+c(k-j)]+c(P+M)>0.
\]
Then
\[
 G_a\rho_m-G_m\rho_a=p(t-1)Z_c/c>0.
\]
Therefore every term on the right of
\[
\begin{aligned}
 N_1\rho_m-N_{1m}\rho_a
 ={}&JV_a\{H_a(G_a\rho_m-G_m\rho_a)
              +G_m\rho_a(H_a-H_m)\}\\
   &+CAkj\rho_a\rho_m(L_m-L_a)
\end{aligned}                                                    \tag{5}
\]
is positive. It suffices to prove N_{1m}>0.

## Second comparison: remove ell with a compensating change of g

Set the comparison g to S=g+ell, retaining the other parameters. Define
\[
\begin{gathered}
 Q_v=1+bS,\quad D_{Bv}=Q_v+kh,\quad Z_v=IQ_v,\quad
 J_v=D_{Bv}+aZ_v>0,\\
 V_v=1+i+jp+k(h-S)>0,\\
 L_v=p(WD_{Bv}+Z_vD_A)>0,\\
 N_{1v}=G_mJ_vV_vH_m-CAkj\rho_mL_v.
\end{gathered}
\]
The following identities prove a strict comparison:
\[
 V_a-V_v=k\ell(1+cp)>0,\qquad
 L_vJ-L_mJ_v=pR_1k\ell(D_{Bv}+bhI)>0,
\]
and
\[
 N_{1m}J_v-N_{1v}J
 =G_mH_mJJ_v(V_a-V_v)+CAkj\rho_m(L_vJ-L_mJ_v)>0.          \tag{6}
\]
Since J,J_v>0, it remains to prove N_{1v}>0.

## The q=0 affine inequality, including its boundary explicitly

This is the q=0 specialization of the older threshold/slope argument.
It does not invoke a theorem requiring q>0: all identities and strict
comparisons needed at q=0 are displayed here. In particular
E=pW>0, so no strict positivity is lost when q is zero.

Put E=pW, H_m=D_A/c+E, J_b=1+aI, E_2=p(W+ID_A), and
b_0=D_A/M. The expression N_{1v} is affine in b. At b_0,
\[
 J_v=hjR_1/M,\qquad L_v=hiR_1E/M,
\]
so
\[
 N_{1v}(b_0)=\frac{hjR_1}{M}
 [G_mV_vH_m-CAik\rho_mE].                              \tag{7}
\]
The exact identities imply the strict bounds
\[
 hG_m=c(pF_c+P\rho_m)>cP\rho_m,\quad
 V_v>k(h-S),\quad
 P(h-S)=hAi+h(1+I)+M>hAi,\quad H_m>E.
\]
Hence the bracket in (7) is positive.

The slope of N_{1v} is S times
\[
 \Sigma=G_mV_vH_mJ_b-CAjk\rho_mE_2.
\]
We use
\[
\begin{aligned}
 iH_mJ_b-jE_2&=iD_AJ_b/c-pIMk,\\
 (P-j)J_b-PAI&=P-j+IJ_b>0,\\
 F_cH_m-\rho_mkM
 &=\frac{PD_A+PM+hB_0D_A}{c}\\
 &\quad+p[PW+M(j+k)+hB_0W]>0,
 \qquad B_0=k-j+j/c>0.
\end{aligned}                                                    \tag{8}
\]
Since P(h-S)>h(P-j), the second identity gives
(h-S)J_b/h>AI. Using the preceding bounds, and replacing C=c-1 by c
in the negative term, yields
\[
\begin{aligned}
 \Sigma
 &>ck[pF_c(h-S)H_mJ_b/h+A\rho_m(iH_mJ_b-jE_2)]\\
 &>ckp[F_c(h-S)H_mJ_b/h-A\rho_mIMk]\\
 &>ckpAI(F_cH_m-\rho_mMk)>0.
\end{aligned}
\]
Every dropped term is strictly positive. Thus the affine slope is positive,
and b>=b_0 gives N_{1v}(b)>=N_{1v}(b_0)>0. Equations (6) and (5) give
N_{1m}>0 and N_1>0, contradicting (4). The local exclusion is proved.

## Verification and scope

The self-contained certificate.py checks five positive principal determinants,
all 30 resident/growth equations and 31 further polynomial identities, including
both normalized comparisons and every q=0 threshold/slope identity. Arithmetic
uses integer polynomial dictionaries and all checks remain active under
Python -O. The written inequality proof supplies sign reasoning beyond those
identities. It is not advertised as a complete Lean formalization.

The excludes(key,active,record) function accepts only the exact canonical key
and ordered core selector. It requires selected-support membership, every
resident Cramer-sign fact, all four high guards and the one weak low guard,
and rejects malformed types and conflicting sign facts. The calling coverage
checker must establish a positive full equilibrium and positive selected
weights. Other roots/selectors and any whole-class claim require separate
coverage and strict replay.

This proves a universal statement for all positive parameters of the specified
sign pattern, not a statement inferred from one coefficient matrix. Zero low
guard is allowed; zero interaction magnitudes and zero facet/strict signs are
not silently added to the theorem.

