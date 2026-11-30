= Two optional positive inputs around Profile A <app-profile-a-family>

The actual-population argument in @app-profile-a extends uniformly to two additional nonnegative coefficients. In its displayed species order set
$ M=mat(-1,a,u,0,-b,c;
 -d,-1,e,0,0,v;
 0,0,-1,-f,0,g;
 0,0,h,-1,i,0;
 j,0,0,0,-1,0;
 -k,0,0,-l,0,-1), quad r=-M bold(1). $
The twelve coefficients $a,b,c,d,e,f,g,h,i,j,k,l$ are strictly positive, while $u,v>=0$. In particular, the constants are $r_0=1-a-u+b-c$ and $r_1=1+d-e-v$. The three nonempty optional patterns have canonical keys
#table(columns: (1fr, 2fr, 2fr), inset: 5pt,
  [Optional positive entries], [Canonical key], [Displayed to canonical order],
  [$u>0,v=0$], [`1e9530a20:140500800`], [$(5,0,4,3,1,2)$],
  [$u=0,v>0$], [`4e5509a20:440500800`], [$(5,0,2,3,1,4)$],
  [$u>0,v>0$], [`2e5c58920:240018800`], [$(5,0,4,2,1,3)$],
)
These are two thirteen-interaction classes and one fourteen-interaction class. The fourth optional pattern, $u=v=0$, is the original Profile A.

Select a nonempty subset of supports $7,15,23$, both supports $27,57$, and a nonempty subset of supports $44,45,46$. Assume only that each selected equilibrium is physical and each selected mixture mass is strictly positive. There are $49$ such support families. We prove that their mean growth vector cannot be componentwise nonpositive. No sign of an individual invasion rate is an additional hypothesis. In particular, the sign of $c l h-u$ will follow from the hypothetical saturation inequalities.

For original coefficients with a positive equilibrium $z$, abundance scaling and division of each growth row by its positive diagonal magnitude give this normalized matrix. Each normalized differential equation retains its own positive row speed. Dividing a nonpositive mean-growth inequality by that speed preserves its sign; this does not assert a common change of time for independently scaled rows.

== Actual populations and the first comparisons

Keep the notation
$ P=1+a d, quad Q=P+b j, quad K=1+c k, quad H=1+f h+g h l, \
 L=K(1+f h)+g h l, quad J=k+i j l, \
 N=b j H+c f h k+c i j l+c k+f h+g h l+1, \
 theta=c l h-u, quad L_u=L+g k u, quad N_u=N+u[g k+j i(f+g l)]. $
The principal determinants on supports $7,15,23,27,44,45,46,57$ are
$ P, quad P(1+f h), quad Q, quad Q, quad H, quad L_u, quad H, quad 1+b j+c J. $
Every one is strictly positive, including at either optional-zero boundary.

Let $A,C$ be the actual weighted mean populations within the source and terminal blocks, respectively; let $B,D$ denote the actual equilibria on supports $27,57$. Affine growth preserves the block averages. With the rates $G_A,U_A,E_B,G_B,G_C,V_C,G_D,I_D$ defined in @app-profile-a, saturation gives exactly its four weighted inequalities, together with $g_3(A)<=0$ and $g_0(C)<=0$.

The fixed face $B$ now has
$ p=frac(a e+a v+u+c,Q)>0, quad B_0=1-p, quad B_4=1-j p, \
 B_3=1-h-i j p, quad G_B=1+k p+l(1-B_3)>0. $
The other fixed face satisfies
$ (1+b j+c J)G_D=N+(a+u)(f i j+g J)>0. $
Thus the saturated rows force $U_A,E_B>0$.

For $X=A_2>0$, $T=A_0-B_0$, $V=B_4-A_4$ and $R=B_3-A_3$, actual resident-row differences give
$ P T=(a e+u)X+b V, quad G_A=j T+V, \
 E_B=f R-X, quad g_3(A)=h X+R-i V<=0. $
Consequently
$ P f i G_A-Q E_B=[f i j(a e+u)+Q(1+f h)]X-Q f g_3(A)>0. $
It follows that $G_A>0$, $G_A/E_B>Q/(P f i)$, and $V_C>0$.

The source separation in @app-profile-a is unchanged: put $F=1+h(f-g)-i$. Then $g_3(7)=F$, $(1+f h)x_3(15)=F$, and $g_3(23)=F+i x_4(23)$. Physical support $15$, if selected, cannot share the source block with $7$ or $23$ under $g_3(A)<=0$. Thus the source is either $15$ alone or a subset of $7,23$.

Now take $T=A_0-C_0$, $X=C_2-A_2$, $R=C_3-A_3$, $Z=C_5>0$ and $V=A_4>=0$. The unchanged rows 2 and 3 imply
$ (1+f h)X=g Z+f i V-f g_3(A)>0. $
Also $R>0$: it is $C_3$ for sources $7,23$, and $h g Z/(1+f h)$ for source $15$ alone. The actual row 5 gives $U_A=k T-l R-Z<k T$, so $T>0$. Rows 0 and 1 give the strengthened comparison
$ a G_C=P T+b V+(c+a v)Z-g_0(C)+(a e+u)X>P T. $
Hence $G_C/U_A>P/(a k)$; in particular $G_C>0$, and the saturated row 1 forces $I_D>0$.

== The terminal residual determines the needed sign

Set $X=C_2>0$, $W=D_4>0$, $Y=C_1>=0$ and $E=g_0(C)<=0$. Elimination of the common resident rows gives
$ K V_C=j theta X-[K+j(b+c l i)]W-j a Y+j E, \
 K G_D=L_u X+[-f i K+g(k b-l i)]W+g k a Y-g k E. $
The first identity forces $theta>0$, since $V_C,W,X>0$, $Y>=0$ and $E<=0$. This is a consequence of saturation, not a restriction imposed on $u$.

The exact identities
$ L_u dot (K+j(b+c l i))+j theta[-f i K+g(k b-l i)]=K N_u, \
 L_u+g k theta=K H>0 $
then yield
$ K(j theta G_D-L_u V_C)=K N_u W+j a K H Y-j K H E>0. $
Its first term is strictly positive and the others are nonnegative. Therefore $G_D/V_C>L_u/(j theta)$. Equality in either unused saturated row is allowed throughout.

For the final comparison let $T=D_0-B_0$, $Z=D_5>0$ and $b_1=B_1>0$. The fixed-face equations imply
$ G_B=J T+Z, quad I_D=d T-b_1-v Z, \
 a I_D=Q T-(c+a v)Z, \
 Q G_B-a J I_D=[Q+(c+a v)J]Z>0. $
Thus $G_B/I_D>a J/Q$. All eight rates are positive before division. Multiplying the four saturated inequalities cancels the positive block masses and bounds their rate product by one. The four strict comparisons instead give a lower bound $L_u J/(f i j theta k)>1$, because
$ L_u J-f i j theta k
 =k L+i j l(1+f h+c k+g h l)+u(g k J+f i j k)>0. $
This contradiction proves the local theorem for all $u,v>=0$ with the displayed row-5, column-4 entry exactly zero.

== Verification and precise scope

The independent literal-system audit checks $117$ identities, $17$ positive-polynomial certificates and three deliberately false identity controls. A separate reconstruction checks $58$ identities. The application gate binds all matrix entries and the unique canonical relabelling, accepts all $147$ minimally guarded families across the three keys, and rejects $6473$ malformed or out-of-scope controls.

Fresh complete class coverage has four roots for each key: nine applications of the local theorem and four arithmetic refutations per class. In total, the twelve roots have $39$ obligations, comprising $27$ analytic applications and twelve distinct arithmetic queries. Both Z3 and proof-checking cvc5 independently refute each selected assertion subset. The central consumer reconstructs the complete obligations and exact checked subsets before publication.

The Lean modules #raw("ProfileAUVExclusion") and #raw("ProfileAUVMatrix") prove the shared scalar exclusion and derive its hypotheses from the actual displayed matrix, physical selected resident equilibria, and the six saturated mean-growth rows. Unselected faces may have zero weight and require no physicality assumption. The family theorem in the verification section proves coverage and qualitative permanence for all three classes. When the interaction $M_(5,4)=-w$ is present, the loss becomes $U_A=k T-l R+w V-Z$. The new supports, including 39, are treated in @app-profile-a-w and @app-profile-a-uvw.
