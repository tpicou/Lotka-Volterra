#set par(spacing: 0.55em)
#show math.equation.where(block: true): set block(above: 0.4em, below: 0.4em)
= A sign-sensitive positive-input five-support extension <app-positive-five>

Add $B_(3 1)=ell>0$ to the matrix of @app-five. Normalization to the positive full equilibrium $bold(1)$ changes the intrinsic growth in row 3 to $1-c-ell$; the other rows are unchanged. Normalizing resident coordinates and dividing growth rows by positive constants preserves the supports, signs and mixture inequalities used here. The old species map to canonical species $(3,1,2,4,5,6)$, giving #raw("7298a2210:601020200"). We use the old coordinates throughout this proof.

*Lemma.* Assume positive resident equilibria on $12,28,41,49,50$ and
$ lambda_1 (50)>0, quad lambda_3 (41)>0, quad lambda_4 (49)>0,
  quad lambda_6 (28)>0, quad lambda_2 (49)<=0. $
There is no positive mixture with nonpositive means in rows 1,3,4,5,6. The conclusion includes replacing 12 by 14 or including both; canonically these selectors are $(10,26,44,49,52)$, $(11,26,44,49,52)$ and their union. Neither $c>1$ nor a sign for $lambda_3 (49)$ is assumed.

*Changed face algebra.* Retain $P,Q,T,D_A,D_B,r_5$ and the unchanged numerators $F,H,J,K$ from @app-five, and write $D=D_41=P+j f$. Thus
$ P=1+a i, quad Q=1+b g, quad T=1+c d, quad
  D_A=P+k h, quad D_B=Q+k h, quad r_5=1-g+h. $
Put $C=j(d-e)-k$, $W=j+k g$ and $L=k T+j e$. The changed numerators are
$ U=T(1+i-k)+j(f-e+d ell), quad V=U+L r_5, $
$ G=D+c((d-e)P+f k)+a ell C. $
For clarity the unchanged ones are
$ F=D(1-g)-h C, quad H=(1+d)D_A+e(h j-g P)+f W, $
$ J=D_B+a(i-j)Q, quad K=(1+d)D_B-(e h+f Q)(i-j). $
The six principal determinants at 12,14,28,41,49,50 remain $T,T,T,D,D_A,D_B>0$. At 12,14,28 the species-3 resident numerator decreases by $ell$ and the species-4 numerator increases by $d ell$; all other resident numerators are unchanged. The growth table of @app-five uses the new $U,V,G$ and has the changed species-3 entries
$ lambda_3 (49)=1-c-(a ell W)/D_A, quad lambda_3 (50)=1-c-ell. $

*The necessary inequalities require a sign split.* Suppose a positive saturated mixture exists, with weights $(1,tau,nu,sigma,zeta)$ on $12,28,41,49,50$. Feasibility gives $r_5>0$, and the strict guards give $J,G,H,V>0$. Rows 1,4,5,6 force $a>1$ and $K,F,U<0$. Hence
$ I=i-j>0, quad u=-U/T>0, quad w=-F>0. $
The weak guard at 49 is $D_A-b M<=0$, where $M=h j-g P$, and therefore
$ M>0, quad b>=b_0=D_A/M. $
Set
$ z=c-1+ell, quad A_49=(c-1)D_A+a ell W, quad
  C_49=A_49/D_A, quad R=D_A-a W>0. $
Here $R$ is the species-1 resident numerator at 49, and $z-C_49=ell R/D_A>0$. The positive row-3 contribution at 41 consequently forces $z>0$. It does not force $c>1$.

Rows 6,5,1,4 give, respectively,
$ tau<=-U/V, quad nu>=(r_5 D)/w, quad
  zeta<=((a-1)D_B(1+tau))/J, quad sigma<=((-K)D_A zeta)/(H D_B). $
If $C_49<=0$, discarding its nonnegative row-3 contribution and using $V-U=L r_5$ yields
$ N_(-)=G J V+z(a-1)D_B L F<=0. $
If $C_49>=0$, using the upper bound for $sigma$ instead gives
$ N_(+)=G H J V+(a-1)L F(z H D_B-A_49 K)<=0. $
All denominators cleared here are positive. The equality $C_49=0$ is covered by either branch. We will prove both gaps strictly positive.

*Actual positive coordinates.* Let $v=x_3 (12)>0$ and $t=x_4 (12)>0$. Their exact formulas imply
$ v=(1+c(d-e+f)-ell)/T, quad t=(T-e+f+d ell)/T, $
$ ell=1+c(t-1)-v, quad f=e+t-1+d(v-1), quad k=1+I+j t+u. $
Define
$ A=c P+a j ell, quad Z=h(j+c k)+(1-g)A, quad J_b=1+a I, $
$ E=e M+f W, quad B_0=W+k M. $
In particular $A,E,J_b>0$. An explicit positive identity proves $Z>0$:
$ j Z=M(j+c k)+j A+g S, $
$ S=j(1+a I)+a j^2 v
    +c(1+(a-1)j+(a+1)I+a I^2+P u+j t(1+a I))>0. $
Also
$ h j G+A F=D Z, quad j(h-a g)=M+g(1+a I)>0, $
so $h>a g>g$. The following differences are strictly positive:
$ Delta_V=V-L(h-g)=T(1+I+j t)+j e>0, $
$ Delta_A=A(h-g)-h(a-1)(c i+ell j)
    =c(h(1+I)+M)+j ell(h-a g)>0, $
$ Delta_J=(h-g)J_b-h(a-1)I=(h-a g)(1+I)+g(a-1)>0. $
They provide the needed comparisons without discarding the compensating term $D Z$.

*The branch $C_49<=0$.* Direct expansion gives
$ h j N_(-) &=h j G J Delta_V+L D Z J(h-g) \
   &quad +L w(Delta_A J+h(a-1)((c I+j)J+j z(J-D_B))). $
Every term is positive, since $J-D_B=a I Q>0$ and $z>0$. This contradicts the necessary $N_(-)<=0$.

*The threshold for the other branch.* The expression $N_(+)$ is affine in $b$. At $b_0=D_A/M$,
$ J(b_0)=(h j R)/M, quad D_B(b_0)=(h B_0)/M, quad B_0=j D_A-a i W, $
$ M N_(+)(b_0)=h R N_0, quad
  N_0=j G H V+(a-1)L F B_1, $
$ B_1=((c-1)i+ell j)E+ell(1+d)B_0. $
The remaining threshold gap is
$ P_0=(c i+ell j)H-B_1=i E+(1+d)(c i D_A+a i ell W)>0. $
Consequently
$ h N_0=h j G H Delta_V
    +L(D Z H(h-g)+w Delta_A H+w h(a-1)P_0)>0, $
and $N_(+)(b_0)>0$. This evaluates the affine expression with other parameters fixed; the threshold need not itself realize all original root signs.

*Three exact positive-polynomial certificates.* The slope argument uses
$ R_d=Z D_A-c k M h, quad R_f=Z W+c k M(1-g), $
$ R_c=j Z D_A+c k M(h k+P(1-g)). $
All three are positive. To give a finite certificate, put $alpha=a-1>0$ and $rho=c/ell>0$. With $z=c+ell-1>0$ the exact change of coordinates is
$ c=((1+z)rho)/(1+rho), quad ell=(1+z)/(1+rho), quad
  t=(v+z)/c, quad k=1+I+j t+u, quad h=(M+g P)/j, $
$ P=1+(1+alpha)(j+I). $
Thus every physical point under consideration maps to positive coordinates $(alpha,I,j,g,M,u,v,z,rho)$. Define polynomial numerators
$ c_n=rho(1+z), quad q_n=1+rho, quad
  k_n=c_n(1+I+u)+j(v+z)q_n, quad h_n=M+g P, $
$ a_n=c_n P+(1+alpha)j(1+z), quad
  z_n=h_n(j q_n+k_n)+j(1-g)a_n, $
$ d_n=P j c_n+k_n h_n, quad w_n=j c_n+k_n g. $
Clearing positive denominators gives
$ j^2 c_n q_n R_d=z_n d_n-j c_n k_n M h_n, $
$ j c_n q_n R_f=z_n w_n+j c_n k_n M(1-g), $
$ j c_n q_n R_c=z_n d_n+k_n M(h_n k_n+P(1-g)j c_n). $
The expanded right sides have respectively 1306, 411 and 1314 nonzero integer coefficients, all strictly positive; each has minimum coefficient 1. These 3031 coefficients form exact certificates for $R_d,R_f,R_c>0$. An integer polynomial dictionary implementation reconstructs them, while an independent symbolic computation substitutes directly into the three margins and compares every coefficient after clearing the displayed denominators. This positivity assertion holds on a domain containing every relevant physical point; no independence assumption about the original face quantities is needed.

*The slope is positive.* The three certificates imply
$ R_star=j Z H+c k M F
    =j d R_d+j e M(Z+c k h)+j f R_f+R_c>0. $
The slope of $N_(+)$ with respect to $b$ is $g S_b$, where
$ Y=z H-A_49(1+d-f I), quad
  S_b=G H V J_b+(a-1)L F Y. $
Put
$ D_1=c i D_A J_b+a ell j(I D_A+W), quad
  Y_1=c I P+j+a ell j I, $
$ X_(+)=(1+d)D_1+e M Y_1+f(j W+j I D_A)>0. $
The cancellation
$ (c i+ell j)H J_b-j Y=X_(+)-c I k M f $
leads to the complete positive decomposition
$ h j S_b &=h j G H J_b Delta_V+L D Z H Delta_J \
  &quad +L h(a-1)I(P Z H+f R_star) \
  &quad +L w h(a-1)X_(+)+L w Delta_A H J_b>0. $
Thus $N_(+)$ has positive slope and, because $b>=b_0$, satisfies $N_(+)(b)>=N_(+)(b_0)>0$. This contradicts its necessary nonpositivity and finishes the second branch.

*Variants and verification.* Removing species 2 from 14 leaves the same positive species-3 and species-4 residents, preserves growth rows 1,3,4,6, and decreases row 5 by $g(1+b)>0$. Transfer its mass to 12, combining masses if necessary. This preserves the mean inequalities used above and all five guards, proving the two additional variants.

The exact checker verifies 64 polynomial identities, including six positive determinants, 36 face equations and every displayed gap identity, together with the 3031 positive coefficients. Independent symbolic matrix inversion checks six determinants, 17 resident coordinates and 36 growth equations. The applicability audit accepts the three valid selector variants and rejects 177 malformed or omitted-guard fixtures. Complete coverage regenerates nine roots and checks 21 obligations: 11 arithmetic refutations replayed by both Z3 and proof-checking cvc5, six guarded analytic exclusions and four finite sign exclusions, with the established three controls. The pattern-specific positivity proof is the displayed argument supported by exact arithmetic; it is not claimed as an end-to-end Lean formalization.
