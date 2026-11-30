= Physical terminal endpoints for correlated rectangles <app-physical-rectangles>

The next theorem permits two optional interactions simultaneously. It supplies the analytic exclusions for the following literal patterns, with no assumption that either nonzero optional coefficient is small:
#table(columns: (2fr, 1fr, 1fr), align: left,
 table.header([Canonical key], [Coefficient $k$], [Coefficient $m$]),
 [#raw("1c9528c10:180408010")], [$k>0$], [$m=0$],
 [#raw("589528c10:580408010")], [$k=0$], [$m>0$],
 [#raw("5c9528c10:580408010")], [$k>0$], [$m>0$])
Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$. With case-to-displayed permutation $(5,2,4,1,3,0)$, all three matrices have the form
#block(width: 100%, breakable: false)[
$ B=mat(-1,0,a,0,b,0;
 0,-1,0,c,-d,0;
 -e,0,-1,0,0,0;
 -m,-f,g,-1,0,-h;
 -i,j,0,0,-1,0;
 k,0,0,l,0,-1), quad r=-B bold(1). $
]
Here $a,b,c,d,e,f,g,h,i,j,l>0$ and $k,m>=0$. Species and support masks are zero based. Every selected support is physical and every selected mixture mass is strictly positive.

== Exact families and the source reduction

The main family consists of $7,27,45,56$, with either or both of $23,60$ optional. Require the four strict gains $g_4 (7),g_5 (27),g_1 (45),g_2 (56)>0$, the weak guards $g_3 (7)<=0,g_0 (56)<=0$, and $g_0 (60)>0$ when $60$ is selected. A second family uses $7,27,45,57$, optionally adding $23$; it requires the same four respective gains and only $g_3 (7)<=0$.

#table(columns: (1.6fr, 2.2fr, 1.1fr), align: left,
 table.header([Canonical families], [Strict guards $(i,S)$], [Weak guards]),
 [$(21,42,51,60)$ with optional $46,23$],
 [$(2,42),(0,60),(3,51),(1,21)$; also $(5,23)$ when $23$ is selected],
 [$(4,42),(5,21)$],
 [$(42,51,53,60)$ with optional $46$],
 [$(2,42),(0,60),(3,51),(1,53)$],
 [$(4,42)$])
Only these exact families are covered. There is no inference from containment of a smaller support family.

#block(width: 100%, breakable: false)[
Put
$ A=1+a e, quad L=1+b i, quad M=A+b i, quad B_0=b e, \
 H=1+h l, quad u=a/b, quad q=b i, quad Q=b k, quad zeta=b m, \
 t=x_1 (27)-1, quad Z=x_3 (27)-1. $
]
#block(width: 100%, breakable: false)[
The actual resident equations give
$ E_B=-g_2 (27)=(B_0 j t-M)/L, quad V_C=-g_4 (45)=j-M/A, \
 Z=t/c+d(a i+j t)/(L c), \
 h=Z+g+f t+zeta(j t-u)/L. $
]
The nonpositive mean rows force $E_B,V_C>0$. Consequently $t>0$, $j>M/A>1$, $j t>u$, $Z>0$ and $h>g$. Substituting the last identity into the weak source guard yields
#block(width: 100%, breakable: false)[
$ f(d-c-t)>=1+Z+g(1+B_0/A)
       +zeta[1/A+(j t-u)/L]>0. $
]
Thus $delta=d-c-t>0$, including when the weak rate is exactly zero.

#block(width: 100%, breakable: false)[
Define the source quantities
$ G_A=M/A+j(d-c), quad U_A=l+Q/A-1, \
 D_theta=M/A+j d, quad theta=G_A/D_theta, \
 V=f d-(g B_0+zeta)/A, \
 w=f(d-c)-1-h-(g B_0+zeta)/A>=0. $
]
#block(width: 100%, breakable: false)[
The exact face-$23$ equations are
$ x_4 (23)=theta, quad
 g_3 (23)=-w+theta V=P_E/D_theta>0, \
 g_5 (23)=-U_A+(Q/A)theta, \
 P_E=c f M/A+j c(g B_0+zeta)/A+D_theta (1+h)>0. $
]
As $D_theta-G_A=j c>0$, we have $0<theta<1$ and $V>0$. Let $lambda$ be the fraction of the total source mass at $23$, or zero when $23$ is absent. Row $3$ gives
#block(width: 100%, breakable: false)[
$ 0<=lambda<=lambda_*:=w/(theta V)<1. $
]
If $w=0$ and $23$ has positive mass, this is already impossible. The effective source gain and loss are
#block(width: 100%, breakable: false)[
$ G_s=G_A (1-lambda)>0, quad
 U_s=U_A-(Q/A)theta lambda. $
]
Row $5$ and the strictly positive gain at $27$ force $U_s>0$, hence $U_A>0$. At the source endpoint,
#block(width: 100%, breakable: false)[
$ G_s=P_E/V, quad U_s=U_E/V, quad
 U_E=(l-1)V+(Q/A)(f c+1+h). $
]
No sign is imposed on the artificial endpoint loss $U_E$.

#block(width: 100%, breakable: false)[
For the middle communities and the algebraic terminal $57$, write
$ G_B=1+l Z+Q(j t-u)/L>0, \
 G_C=H(1+d)+c[f+(g B_0+zeta)/A]+c h Q/A>0, \
 G_v=(M+B_0 j)/L>0, \
 I_v=[d(u q-j)/L-1]H-c(f-g)
       -c(zeta+h Q)(u+j)/L. $
]
The rate at row $1$ of $45$ is $G_C/H$. The quantities $G_v,I_v/H$ are the gain and loss expressions at $57$; no virtual equilibrium is assumed physical when that support is absent.

== A positive source gap with both optional inputs

We first prove the two algebraic inequalities
#block(width: 100%, breakable: false)[
$ F_4=G_A G_v G_B G_C-U_A E_B V_C I_v>0, \
 F_5=P_E G_v G_B G_C-U_E E_B V_C I_v>0. $
]
They hold regardless of the signs of $I_v,U_E$. The gap is affine in $lambda$, so these endpoint inequalities imply
#block(width: 100%, breakable: false)[
$ G_s G_v G_B G_C-U_s E_B V_C I_v>0 $
]
for every allowed source fraction. This already excludes the families with actual terminal $57$.

Here is a complete finite construction of the new positive polynomials. Set $nu=V_C>0$, $omega=E_B>0$ and, for this construction only, write $B=B_0$:
#block(width: 100%, breakable: false)[
$ A=1+B u, quad L=1+q, quad M=A+q, \
 J=M+A nu, quad T=A(M+L omega), quad D_t=B J, \
 j=J/A, quad t=T/D_t, quad d=c+delta+t, \
 Z=t/c+d(A+omega)/(B c), \
 h=Z+g+f t+zeta(1+omega)/B. $
]
These are identities obtained from the actual positive losses, not additional feasibility restrictions.

For $0<=Q<A$, put $kappa=Q/(A-Q)>=0$, $l_0=U_A>0$, $E=1+kappa$, $ell=E l_0+1$ and $Q_n=A kappa$. For $Q>=A$, put $kappa=Q/A-1>=0$, $l_0=l>0$, $E=1$, $ell=l_0$ and $Q_n=A(1+kappa)$. In both branches $l=ell/E$ and $Q=Q_n/E$. This covers every $Q>=0,l>0$ with $U_A>0$.

#block(width: 100%, breakable: false)[
Define
$ D_n=(c+delta)D_t+T, quad D=B D_t c, \
 Z_n=B T+D_n (A+omega), \
 h_0=Z_n+g D+f T B c, quad h_1=(1+omega)D_t c, \
 H_0=D E+h_0 ell. $
]
Then $h=(h_0+zeta h_1)/D$. Define the following polynomial components:
#block(width: 100%, breakable: false)[
$ P_0=c f M A B D+c g B D_t D+(M B+D_n)A(D+h_0), \
 P_1=D+A(1+omega)(M B+D_n), \
 G_n=A M+B J, \
 B_n=D E+ell Z_n+Q_n (1+omega)B J c. $
]
#block(width: 100%, breakable: false)[
$ C_0=A H_0 (D_t+D_n)+c f D D_t A E
      +c g B D D_t E+c h_0 Q_n D_t, \
 C_1=A(1+omega)ell(D_t+D_n)+D E+c(1+omega)Q_n D_t, \
 J_0=D_n (A u q-J)-A D_t L. $
]
#block(width: 100%, breakable: false)[
$ I_0=J_0 H_0-c(f-g)A D_t L D E-c h_0 Q_n (A u+J)D_t, \
 I_1=J_0 (1+omega)ell-(A u+J)D E
      -c(1+omega)Q_n (A u+J)D_t. $
]
#block(width: 100%, breakable: false)[
$ U_0=(ell-E)(f D_n A-g B D_t)B c
      +Q_n [(f c+1)D+h_0], \
 U_1=-B(ell-E)+Q_n (1+omega), \
 U_n=A(ell-E)+Q_n, quad A_n=M B+D_n-c D_t. $
]
#block(width: 100%, breakable: false)[
The three reduced increment polynomials are
$ R_4=A_n G_n B_n C_1-U_n omega nu A B D I_1, \
 R_(5,1)=G_n B_n (P_0 C_1+P_1 C_0)
           -omega nu A^2 B D(U_0 I_1+U_1 I_0), \
 R_(5,2)=G_n B_n P_1 C_1-omega nu A^2 B D U_1 I_1. $
]
#block(width: 100%, breakable: false)[
Exact denominator clearing gives
$ A^3 L D_t^2 D^2 E^2 F_4
       =K_4+zeta B J^2 c R_4, \
 A^4 L D_t^2 D^3 E^2 F_5
       =K_5+zeta B J^2 c R_(5,1)
              +zeta^2 B^2 J^3 c^2 R_(5,2). $
]
Here $K_4,K_5$ are the corresponding numerators at $zeta=0$. In particular the complete source constant is
#block(width: 100%, breakable: false)[
$ K_5=J P_0 G_n B_n C_0-B J U_0 omega nu I_0 A^2 D. $
]
Its full expansions have 3,546,373 positive coefficients in the low branch and 1,503,261 in the high branch. The formulas above therefore also specify this reused certificate completely.

For completeness, the smaller sufficient certificate for $K_4>0$ can be constructed without the actual-loss substitution. At $zeta=0$ put $v=j t-u>0$, so $j=(u+v)/t$, $d=c+t+delta$ and $Z=t/c+d u/c+d v/(L c)$. Define
#block(width: 100%, breakable: false)[
$ D_c=c L, quad Z_c=L t+d u L+d v, \
 h_c=Z_c+(g+f t)D_c, quad H_c=D_c E+h_c ell, \
 I_c=d(u q t-u-v)-L t, quad W_c=u(t+1)+v. $
]
#block(width: 100%, breakable: false)[
$ B_c=D_c E+ell Z_c+c Q_n v, \
 C_c=A H_c (1+d)+c A f D_c E+c g B D_c E+c h_c Q_n, \
 J_c=I_c H_c-c(f-g)D_c L t E-c h_c Q_n W_c. $
]
#block(width: 100%, breakable: false)[
The exact clearing identity is
$ D_c^2 A E^2 [(t+delta)G_B G_C-t U_A I_v]
    =(t+delta)B_c C_c-c U_n J_c. $
]
The right side has 7,640 positive coefficients in the low branch and 2,916 in the high branch, in variables $(c,t,delta,g,f,B,u,q,v,kappa,l_0)$. Also
#block(width: 100%, breakable: false)[
$ (G_A G_v)/(E_B V_C)>(t+delta)/t, $
]
because $G_A>j(t+delta)$, $G_v>B j/L$, $E_B<B j t/L$ and $V_C<j$. If $I_v<=0$, the four-core gap is immediate; if $I_v>0$, the last two inequalities prove it. Thus $K_4>0$. All reused polynomials retain positive terms at $kappa=0$, covering $Q=0$ and $Q=A$ directly.

The complete new expansions, in the ordered variables $(c,delta,g,f,B,u,q,nu,omega,l_0,kappa)$, are:
#table(columns: (1.2fr, 1fr, 1fr, 1fr), align: right,
 table.header([Branch], [$R_4$], [$R_(5,1)$], [$R_(5,2)$]),
 [$Q<A$], [65,597], [675,111], [113,447],
 [$Q>=A$], [23,113], [275,391], [43,688])
All 1,196,347 coefficients are strictly positive integers, with no omitted remainder. Each polynomial has positive monomials independent of $kappa$; all its other variables are strictly positive. Since $zeta>=0$ and every cleared denominator is positive, the two source-gap inequalities follows. This proves the strict virtual-terminal gap, including both optional-edge zero boundaries.

== The physical interval for terminal $56$

Fix the *actual* source fraction $lambda$. Thus $G_s,U_s>0$ have already been established from the mixture. We do not assume positivity of losses at both artificial fraction endpoints.

#block(width: 100%, breakable: false)[
Hold $u,B_0,q,Q,zeta$ and the other coefficients fixed, and define
$ b_0=L/(u+j), quad b_1=q/(j-1), \
 Delta=a+b j-L=b(u+j)-L. $
]
The weak guard $g_0 (56)=-Delta<=0$ gives $b>=b_0$. Physicality of resident $4$ gives $x_4 (56)=1+q/b-j>0$, hence $b<b_1$. Since $j>1+q/A$, we have $b_1<A$. Therefore
#block(width: 100%, breakable: false)[
$ 0<b_0<=b<b_1<A. $
]
#block(width: 100%, breakable: false)[
Physicality of resident $5$ is equivalent to
$ N_5 (b)=b S_5+l zeta-Q>0, quad
 S_5=H+l(f-g)=1+l(h+f-g)>0. $
]
Thus $N_5 (b_1)>0$. The terminal gain and cleared loss are
#block(width: 100%, breakable: false)[
$ G_D=1+B_0/b, \
 I_D=[d(q/b-j)-1]H-c(zeta/b+f-g)-c h Q/b, \
 I_b (b)=b I_D=[d q-b(d j+1)]H-b c(f-g)-c zeta-c h Q. $
]
#block(width: 100%, breakable: false)[
The cleared gap
$ F(b)=G_s (b+B_0)G_B G_C-U_s E_B V_C I_b (b) $
]
is affine in $b$. At $b_0$ the exact identities $G_D=G_v$, $I_D=I_v$ and the strict virtual-terminal gap give $F(b_0)>0$. No physical equilibrium at $b_0$ is asserted.

#block(width: 100%, breakable: false)[
At $b_1$, substitution of $q=b_1 (j-1)$ gives
$ l I_b (b_1)+c N_5 (b_1)
 =-H[c(Q+b_1 l-b_1)+b_1 l(d+1-c)], \
 Q+b_1 l-b_1=b_1 U_A+Q(1-b_1/A)>0. $
]
All terms in the bracket are strictly positive. As $N_5 (b_1)>0$ and $l>0$, we obtain $I_b (b_1)<0$, hence $F(b_1)>0$. Affine interpolation proves $F(b)>0$ throughout the physical interval. This proves the required strict gap for terminal $56$ without requiring a separate favorable ratio comparison at the actual coefficient value.

== Adding terminal $60$

#block(width: 100%, breakable: false)[
Put $I=1+e$. Actual face equations give
$ g_0 (56)=-Delta, quad g_0 (60)=-Delta+a I, \
 -H g_1 (56)=I_D, quad -H g_1 (60)=I_D-c g I. $
]
Let $mu$ be the fraction of the total terminal mass at $60$, or zero when that support is absent. Row $0$ and its strict guard give
#block(width: 100%, breakable: false)[
$ 0<=mu<=mu_*:=Delta/(a I)<1, \
 G_e=I(1-mu)>0, quad I_e=I_D-c g I mu. $
]
If $Delta=0$ and $60$ has positive mass, this already contradicts $mu>0$. Otherwise the endpoint formulas below include $Delta=0$ directly.

#block(width: 100%, breakable: false)[
At $mu_*$ define
$ G_E=a I-Delta=M-b j>0, quad I_E=a I_D-c g Delta. $
]
The first strict sign also follows from $M-b j=(A-b)+b x_4 (56)>0$. The exact comparison identity is
#block(width: 100%, breakable: false)[
$ L(G_E I_v-G_v I_E)
 =Delta[(d j A+M)H+c(M f+g B_0 j)+c j(zeta+Q h)]>=0. $
]
Multiplying the strict virtual-terminal gap by $G_E/G_v>0$ and using this comparison gives
#block(width: 100%, breakable: false)[
$ G_s G_E G_B G_C-U_s E_B V_C I_E>0. $
]
This uses $U_s>0$ but no signs of $I_v,I_E$. The terminal gap is affine in $mu$; its zero endpoint is the strict physical-$56$ gap proved above. Thus
#block(width: 100%, breakable: false)[
$ G_s G_e G_B G_C>U_s E_B V_C I_e. $
]
#block(width: 100%, breakable: false)[
For positive merged masses $alpha,beta,gamma,rho$, the four nonpositive mean rows instead require
$ alpha G_s<=gamma V_C, quad beta G_B<=alpha U_s, \
 gamma G_C<=rho I_e, quad rho G_e<=beta E_B. $
]
They force $I_e>0$ and contradict the strict gap after multiplication and cancellation. The proof covers simultaneous source and terminal insertion and all stipulated weak-rate equalities.

== Shared remaining family and verification scope

The canonical families $(21,51,58,60)$ and $(21,23,51,58,60)$ use the shared comparison of @app-correlated-rectangles. Its case-to-displayed permutation here is $(1,4,2,5,0,3)$. The strict guards are $(1,21),(3,51),(0,60),(2,58)$ and the weak guard is $(5,21)$. The three literal keys above correspond respectively to the positive optional input $eta$, the negative optional input $mu$, and both together; $epsilon=0$. The cited theorem permits all three optional inputs to be nonnegative simultaneously, so its hypotheses cover this joint specialization.

Literal matrix permutations, selected support tuples, resident Cramer signs and required strict/weak rates are checked before applying any exclusion. The terminal checker establishes 69 exact integer-polynomial identities, including seven face determinants and resident systems. An independent audit checks 42 related resident, denominator and increment identities. The 1,196,347 new positive coefficients are regenerated by SymPy and a separate standard-library integer engine with checked exponent encoding; the old constant certificates are also required dependencies. The four generic interpolation, sign and cross-product steps are formalized in #raw("RectangleEndpoints.lean") and independently kernel checked. These checks formalize the stated algebraic pieces; the entire boundary-dynamics bridge is not claimed to be an end-to-end Lean proof.

Finally, a local exclusion is used only within a complete regenerated root/selector certificate. The two twelve-interaction keys have four roots each and the joint thirteen-interaction key has ten. Their finite coverage and independent arithmetic replay are separate from the analytic theorem above; no class count follows from a local support exclusion alone.



