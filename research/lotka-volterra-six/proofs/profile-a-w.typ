= The negative-input extension of Profile A <app-profile-a-w>

We settle the thirteen-interaction class #raw("66a903320:268000300"), whose displayed-to-canonical order is $(5,0,2,1,4,3)$. Its normalized matrix is
$ M=mat(-1,a,0,0,-b,c;
 -d,-1,e,0,0,0;
 0,0,-1,-f,0,g;
 0,0,h,-1,i,0;
 j,0,0,0,-1,0;
 -k,0,0,-l,-w,-1), quad r=-M bold(1). $
All thirteen magnitudes are strictly positive. Abundance normalization at a positive full equilibrium retains positive row speeds; dividing each entire mean-growth inequality by its row speed preserves its sign.

The local arguments use the actual fixed equilibria $B,D$ on supports $27,57$, respectively, and the actual normalized average $C$ of a nonempty selection of terminal equilibria on $44,45,46$. The source average $S$ comes either from a nonempty selection of $7,15,23$, or from both $23,39$. Every selected equilibrium is physical and every selected mass is strictly positive. No weight is replaced. The terminal coordinates satisfy $C_2,C_3,C_5>0$, $C_0,C_1>=0$, $C_4=0$, with resident rows $2,3,5$ zero. The source has $S_0,S_1,S_2>0$ and resident rows $0,1,2$ zero.

Let $alpha,beta,gamma,eta>0$ be the total source, fixed-$B$, terminal and fixed-$D$ masses. Define
$ G_A=g_4(S), quad U_S=-g_5(S), quad E_B=-g_2(B), quad G_B=g_5(B), \
 G_C=g_1(C), quad V_C=-g_4(C), quad G_D=g_2(D), quad I_D=-g_1(D), quad E_C=g_0(C). $
Componentwise nonpositive mean growth would imply
$ g_3(S)<=0, quad E_C<=0, \
 alpha G_A<=gamma V_C, quad eta G_D<=beta E_B, \
 gamma G_C<=eta I_D, quad beta G_B<=alpha U_S. $
Every missing-rate sign used below is derived from these inequalities and actual resident equations.

Put
$ P=1+a d, quad Q=P+b j, quad K=1+c k, quad H=1+f h+g h l, \
 L=K(1+f h)+g h l, quad J_w=k+i j l+j w, \
 N=b j H+c f h k+c i j l+c k+f h+g h l+1, \
 N_w=N+j c w(1+f h). $
All are positive. With $p=(a e+c)/Q>0$, the actual fixed-face formulas are
$ B_0=1-p, quad B_4=1-j p, quad B_3=1-h-i j p, \
 G_B=1+(k+j w)p+l(1-B_3)>0, \
 (1+b j+c J_w)G_D=N_w+a(f i j+g J_w)>0. $
Thus $U_S,E_B>0$ follow from saturation.

== Sources without species 5

For the first source family $S_5=0$, $S_3,S_4>=0$. Resident differences give
$ E_B=f(B_3-S_3)-S_2, \
 f g_3(S)=(1+f h)S_2+E_B+f i(S_4-B_4), \
 P f i G_A-Q E_B=[f i j a e+Q(1+f h)]S_2-Q f g_3(S)>0. $
Hence $S_3<B_3<1$ and $S_4<B_4<1$. Also $G_A>0$ and $G_A/E_B>Q/(P f i)$. Saturated row 4 forces $V_C>0$; since $V_C=j(1-C_0)-1$, this gives $C_0<1$.

Write $T=S_0-C_0$, $X=C_2-S_2$, $R=C_3-S_3$, $Z=C_5>0$ and $V=S_4>=0$. The common resident rows imply
$ (1+f h)X=f i V+g Z-f g_3(S)>0, \
 U_S=k T-l R+w V-Z. $
The extra $w V$ term cannot be discarded. Instead, the terminal resident row 5 gives the exact positive remainder
$ l R+Z-w V=1+k(1-C_0)+l(1-S_3)+w(1-S_4)>0. $
Thus $U_S<k T$ and $T>0$, without requiring $R>0$. Actual rows 0 and 1 give
$ a G_C=P T+b V+c Z-E_C+a e X>P T, $
so $G_C/U_S>P/(a k)$ and $G_C>0$. Saturated row 1 then gives $I_D>0$.

== Sources 23 and 39

Here $S_3=0$ and $S_4,S_5>=0$. The selected physical equilibrium $A$ on face 23 has $A_2=q_2=1+f-g>0$. This strict sign comes from the actual selected face, not merely from $S_2>0$. Resident row 2 gives $S_2=q_2+g S_5$. The exact first comparison becomes
$ P f i G_A-Q E_B
 =[f i j a e+Q(1+f h)]q_2 \
 quad +[f i j(a e g+c)+Q f h g]S_5-Q f g_3(S)>0. $
As before, $G_A/E_B>Q/(P f i)$, $V_C>0$ and $C_0<1$. Furthermore
$ g_3(S)=h S_2+B_3+i(S_4-B_4)<=0, $
so $0<=V=S_4<B_4<1$.

Set $T=S_0-C_0$, $X=C_2-S_2$, $R=C_3>0$ and $Z=C_5-S_5$. Actual resident differences give
$ h X=R+i V-g_3(S)>0, quad g Z=X+f R>0. $
Therefore $X,Z>0$. Again $U_S=k T-l R+w V-Z$. The two identities
$ h g(l R+Z-w V)=H R+(i-h g w)V-g_3(S), \
 H R=H+h g[k(1-C_0)+w]-i $
combine into the decisive positive decomposition
$ h g(l R+Z-w V)
 =(1-V)H R+V[H+h g k(1-C_0)]-g_3(S)>0. $
The first term is strictly positive; the others are nonnegative. No upper bound on the source species-5 population is required. Thus $U_S<k T$, and the same actual row-0/row-1 identity yields $G_C/U_S>P/(a k)$ and $I_D>0$. The terminal coordinate $C_1$ may be positive, so this proof includes the mixture using both terminals 44 and 46.

== Common terminal comparisons and contradiction

Put $W=D_4>0$ and $Y=C_1>=0$. Elimination of literal resident rows gives
$ K(j c l h G_D-L V_C)=K N_w W+j a K H Y-j K H E_C>0. $
The first term is strictly positive and the others are nonnegative. Hence $G_D/V_C>L/(j c l h)$. For the two fixed faces, with $t=D_0-B_0$ and $z=D_5>0$,
$ G_B=J_w t+z, quad a I_D=Q t-c z, \
 Q G_B-a J_w I_D=(Q+c J_w)z>0. $
Thus $G_B/I_D>a J_w/Q$.

All eight rates are now positive. Multiplying the four saturated inequalities and cancelling positive masses gives a product at most one. The four strict comparisons instead give
$ frac(G_A G_D G_C G_B,E_B V_C U_S I_D)
 > frac(Q,P f i) frac(L,j c l h) frac(P,a k) frac(a J_w,Q)
 =frac(L J_w,f i j c l h k)>1, $
where the final strict sign is certified by
$ L J_w-f i j c l h k
 =k L+i j l(1+f h+c k+g h l)+L j w>0. $
This contradiction proves both local exclusions, allowing equality in either unused saturated row.

== Exact class coverage and verification scope

The first local theorem covers 49 possible source/terminal selections; the second covers seven. The literal-system audits independently reconstruct the actual principal face systems and check 165 and 152 identities, respectively, with four false-identity controls each. Separate resident-equation reconstructions and strict application-gate reviews bind the actual matrix, unique canonical permutation, selected supports and physical resident signs.

For this canonical class the authenticated complete scanner output has eight roots. Exhaustive enumeration finds 256 nonempty selections in the relevant components. Existing finite rules exclude 246. Seven remaining selections use the first local theorem and three use the second, including the six-face selection $23,27,39,44,46,57$. The central consumer verifies all ten guarded local applications and all eight finite exhaustion obligations. No arithmetic solver call is needed for these 18 obligations. Each cut is checked against its exact selected subset, and no root is omitted.

The Lean modules #raw("ProfileAWSourcePool") and #raw("ProfileAWSource39") prove the two actual-matrix exclusions from physical resident populations and all six saturated rows; the latter derives $q_2>0$ from the selected physical face 23. #raw("ProfileAWTerminalComparison") provides a separately verified actual-terminal comparison. The family theorem proves that every relevant boundary measure for the original equations lies in one of the eight recorded roots. Combining that coverage with the local exclusions proves qualitative permanence. The three cases that combine this negative input with a positive optional interaction are treated in @app-profile-a-uvw.
