= Compensated comparisons with three optional inputs <app-averaged-extension>

The averaged-population theorem of @app-profile-b permits three additional interactions. Normalize a positive full equilibrium to $bold(1)$ and the diagonal coefficients to $-1$, and use
$ B=mat(-1,-a,-b,0,0,0;
  0,-1,c,d,0,p;
  e,0,-1,n,0,f;
  0,-g,0,-1,h,-i;
  j,-m,0,-k,-1,0;
  0,0,0,l,0,-1), quad r=-B bold(1). $
The coefficients $a,...,l$ are positive and $m,n,p>=0$. Select a nonempty subset of $7,15,23$, both $27,57$, and a nonempty subset of $44,45,46$. Every selected resident population and mixture mass is positive. The following proof excludes a saturated mixture on each of these 49 families, including every optional-zero boundary. It is a local statement for eight profiles; separate complete coverage determines which whole classes are settled.

Let $A,C$ be the actual population averages within the source and terminal groups, and write $B_0,D$ for faces $27,57$. Put
$ P=1+b e, quad D_0=P+a c e, quad K=1+i l, quad v=n+f l, quad d_+=d+p l, $
$ Y=x_3(B_0)-1, quad z=x_3(D)-1. $
Direct resident equations give
$ Y=(g(c+p)+h j(a(c+p)+b)+h m(c+p)+i)/(1+d g+h k+a d h j+d h m)>0, $
$ z=(g+h(j(a+b)+m))/(K+h k)>0, $
$ G_B=g_5(B_0)=1+l Y>0, quad G_D=g_2(D)=1+e(a+b)+v z>e a. $
Saturation forces $E_B=-g_2(B_0)>0$, $U_A=-g_5(A)>0$, $g_3(A)<=0$ and $g_0(C)<=0$.

== Source compensation

Write $S=x_3(A)$, $V=x_4(A)$, $T=1-S$, $R=1-x_1(A)$. The actual source equations yield
$ U_A=l T-1>0, quad R D_0=(d P+c n)T+c f+P p, $
$ h(1-V)-g R=i+T-g_3(A)>0. $
Thus $T>0$, $0<R<1$, $(D_0/P)R>d T$, and $h>g R$, since $V>=0$.
Put $u=x_1(B_0)-x_1(A)$, $X_A=x_2(A)>0$ and $Delta=x_3(B_0)-S=Y+T>0$. Subtracting resident equations gives
$ E_B=e a u-P X_A-n Delta, quad d Delta=u+c X_A. $
In particular $u>0$. With $G_A=g_4(A)$, the exact compensated identity is
$ a e h G_A+a e g_3(A)-h(a j+m)E_B \
 =a(j h X_A+(e(h k+1)+j h n)Delta+e g u)+m h(P X_A+n Delta)>0. $
Define $J_*=j+m/a$. Since $g_3(A)<=0$, this proves
$ e G_A>J_* E_B. $
Hence $G_A>0$, and row 4 forces $V_C=-g_4(C)>0$.

== Terminal signs from actual populations

Face 46 has positive row-0 growth: its numerator over $K+g(c v+d_+)>0$ is
$ D_0 K+g c v+g P d_++h(a(c v+d_+)+b v)>0. $
Also $g_0(44)=P x_0(45)$. Thus physical face 45 cannot coexist with 44 or 46 in a saturated selected terminal group, and 46 alone is impossible. It remains to consider 45 alone or 44 with optional 46.

For 45, write $y=x_3(C)-1$. Then
$ P(x_0(C)-1)=a-b v y, quad V_C=k y-1-m-j(x_0(C)-1), $
$ G_C=g_1(C)=D_0/P+(c v/P+d_+)y. $
If $y<=0$, the first identity gives $x_0(C)-1>0$ and hence $V_C<0$. Therefore $y>0$ and $G_C>D_0/P>d T$. Here $x_1(C)=0$.

For 44 with optional 46, put $q=1-x_1(C)$ and $y=x_3(C)-1$. Both $x_0(C),x_4(C)$ vanish, and
$ K y=g q-h, quad x_2(C)-1=-e+v y, quad g_0(C)=P+a q-b v y. $
Since $g_0(46)>0$, we must have $g_0(44)<=0$. At 44, $q=1$ and $y_44=(g-h)/K$, so $P+a-b v y_44<=0$ gives $y_44>0$. The affine expression
$ g_0(C)=P+a h/g+(a K/g-b v)y $
has positive intercept and nonpositive value at $y_44>0$; its slope is negative. Thus $g_0(C)<=0$ forces $y>0$, and $q=(h+K y)/g>h/g>R>0$. The identity
$ b G_C+c g_0(C)=(b+a c)q+c+b d_+ y $
now gives $G_C>((b+a c)/b)R>(D_0/P)R>d T$, where $(b+a c)P-b D_0=a c>0$. In both terminal alternatives, $G_C>0$ and $0<=x_1(C)<1$. Row 1 therefore forces $I_D=-g_1(D)>0$.

== Two strict products

Put $delta=z-y$, $X=x_2(C)>0$, $W=x_4(D)>0$, $C_1=x_1(C)$ and $Delta_0=x_0(D)-x_0(C)$. Actual row differences give
$ K delta=g C_1+h W>0, quad G_D=X+e Delta_0+v delta, $
$ V_C=j Delta_0+m C_1-k delta-W. $
The strengthened source coefficient also gives the terminal inequality:
$ (a j+m)G_D-a e V_C \
 =a(j X+(j v+e k)delta+e W)+m(G_D-a e C_1)>0, $
because $G_D>e a$ and $C_1<1$. Hence $J_*G_D>e V_C$, and together with the source comparison this yields $G_A G_D>E_B V_C$.

The other strict product follows from
$ x_1(B_0)=1-c-p+d Y>0, quad I_D=c-1-d_+ z<c-1, $
$ T G_B-U_A Y=T+Y>0. $
Indeed $Y G_C>d T Y>T(c-1)>T I_D$, so $G_B G_C>U_A I_D$. Saturation in rows 4,5,1,2, with positive group weights $alpha,beta,gamma,omega$, would require
$ G_A alpha<=V_C gamma, quad G_B beta<=U_A alpha, $
$ G_C gamma<=I_D omega, quad G_D omega<=E_B beta. $
Their product contradicts the two strict comparisons.

== Complete coverage and verification

The local certificate checks 63 integer-polynomial identities; an independent SymPy reconstruction checks 134 identities from the eight literal faces and audits all $8 times 49$ profile/family gates. Complete coverage for the three new classes #raw("5cc468c20:48028800"), #raw("66a903320:60900100") and #raw("76c1a2260:600a2000") has 16 fresh roots and 43 obligations: 27 analytic applications and 16 arithmetic refutations, checked by Z3 and proof-checking cvc5. These are the $m=0$ extensions. The additional roots in four $m>0$ profiles are outside the stated family and are not classified by this result. The written sign argument, independent exact reconstruction and full-root replay are separate verification layers; no new end-to-end Lean formalization is claimed.
