= An endpoint proof with averaged populations <app-profile-4e>

The canonical class `4e4509620:440500400` is covered by an endpoint comparison that retains both source and terminal averages. Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$:
$ B=mat(-1,0,a,0,0,-b;
 0,-1,0,0,0,c;
 0,0,-1,-d,e,0;
 0,f,g,-1,0,0;
 0,-h,0,-i,-1,-j;
 k,0,0,0,l,-1), quad r_0=-B bold(1). $
All twelve magnitudes are strictly positive. The displayed labels are the canonical labels.

The local theorem selects both fixed supports $43,58$, any nonempty terminal subset of $28,29,60$, and a nonempty source subset of either $37,39,45$ or $37,39,53$. The source alternatives overlap, so there are $11$ distinct source choices and $77$ exact support families. Each selected face is physical and each selected mixture weight is strictly positive. No individual invasion sign is an additional hypothesis. We prove that their mean growth vector cannot be componentwise nonpositive.

Set
$ D_0=1+b k, quad q=k a/D_0, quad p=l/D_0, quad alpha=j/c, \
 J=c h+i c f+j, quad Q=1+d g+e i g. $
In particular $0<p<l$. The principal determinants at $28,29,37,39,43,45,53,58,60$ are respectively
$ Q,quad Q,quad D_0,quad D_0,quad D_0,quad D_0(1+d g), \
 D_0+j(l+a e k),quad 1+l J,quad (1+d g)(1+j l)+e i g. $
Every denominator used below is therefore positive.

== Actual blocks and the middle face

Normalize the masses separately within the source and terminal blocks, and denote their actual average population vectors by $A,C$. Growth is affine, so their mean growth rates equal growth evaluated at these averages. Every source has species $0,2,5$ resident. Every terminal has species $2,3,4$ resident and species $1$ absent. Every selected support outside the source block has species $3$ resident, and every support outside the terminal block has species $5$ resident. Saturation consequently gives
$ g_3(A)<=0, quad g_5(C)<=0. $

At the fixed middle face $43$,
$ x_1(43)=1-c(q+p)>0, \
 x_3(43)=1-g-c f(q+p)>0, \
 G_B:=g_4(43)=1+i g+J(q+p)>0, \
 E:=-g_2(43)=e-1-d[g+c f(q+p)]. $
Thus $g<1$. The terminal block and face $58$ have species $4$ resident. Since $G_B>0$, row $4$ saturation forces
$ U_A:=-g_4(A)>0. $
We first prove $G_A:=g_1(A)>0$ and $d f>e$.

#block(breakable: false)[
== Sources without support fifty-three

Suppose the source block is a nonempty subset of $37,39,45$. Put
$ H=1-x_3(A), quad gamma=x_1(A), quad s_A=x_2(A)-1, quad A_5=x_5(A)-1. $
]
These sources have $x_4=0$. Their actual resident and growth equations give
$ s_A=d H-e, quad A_5=q s_A-p, \
 G_A=1+c A_5-gamma, \
 g_3(A)=H-f+f gamma+g s_A, \
 U_A=j A_5-1-h-i H+h gamma. $

At $37,39$, one has $H=1$ and $s_A=d-e>-1$ by physical $x_2>0$. Hence $H+g s_A>1-g>0$. At $45$,
$ H=(f+e g)/(1+d g)>0, quad H+g s_A=f>0. $
Averaging yields $H>0$ and $H+g s_A>0$ throughout this source sector. The weak mean inequality $g_3(A)<=0$ now implies
$ gamma<1, quad f>=H+g s_A. $
Since $U_A>0$ and
$ U_A<j A_5-1-i H, $
we have $A_5>0$, and therefore $s_A>0$. It follows that $G_A>0$ and
$ alpha G_A-U_A
 =alpha+1+h+i H-(alpha+h)gamma>1+i H>0. $ <eq-profile-4e-source-simple>
Moreover,
$ d f>=d(H+g s_A)=e+(1+d g)s_A>e. $
This argument uses the retained mean row $3$ and includes all nested source choices.

== Initial signs when support fifty-three is selected

Now suppose the source block contains $53$ and is a subset of $37,39,53$. Set
$ s=d-e, quad r=c q, quad z=c p, quad A_h=r s-z, \
 G=1+A_h, quad U=alpha A_h-1-h-i, \
 F=f-1-g s, quad P_0=1+g s, \
 H_s=r e+z, quad D_s=1+alpha H_s. $
At the actual face $53$,
$ beta_(53):=x_4(53)=-U/D_s>0, quad g_1(53)=G+H_s beta_(53)>0. $
The last strict positivity follows directly from its Cramer numerator
$ a c d k+a c e h k+a c e i k+a e j k+b k+c h l+c i l+j l+1>0 $
over the positive denominator $D_0+j(l+a e k)$.

Physical $53$ implies $U<0$, so source $37$ has positive row $4$ growth. Source $53$ has zero row $4$ growth. Row $4$ saturation therefore forces source $39$ to be selected, with its loss
$ V_(39)=(alpha+h)A_h-1-i>0. $
Consequently $A_h>0$ and $s>0$; the source $37$ row $1$ rate $G$ is also positive. Source $39$ has zero row $1$ rate, while selected $53$ has strictly positive row $1$ rate. Hence $G_A>0$.

#block(breakable: false)[
With $gamma=x_1(A)>=0$ and $beta=x_4(A)>0$, the exact source averages satisfy
$ G_A=G+H_s beta-gamma, \
 U_A=U+h gamma+D_s beta>0, \
 g_3(A)=-F+f gamma+g e beta<=0, \
 0<beta<=beta_(53). $
]
In particular $F>0$, so $f>1$ and $d=e+s>e$. Thus $d f>e$ here as well. The source ratio $alpha G_A>U_A$ in this sector will follow from a necessary terminal bound below; it is not assumed in the intervening deductions.

== Terminal averaging retains the unused fifth row

In either source sector we now know $G_A>0$ and $d f>e$. Write the actual terminal mean as
$ x_2(C)=1+X, quad x_3(C)=1+u, quad x_4(C)=1+v, \
 x_5(C)=1-w, quad x_0(C)=Z_0>=0. $
The common resident equations are
$ u=g X-f, quad X=-d u+e v, quad v=h-i u+j w. $
Its row $1$ rate is $-M=1-c w$. The other two fixed faces have species $1$ resident, so row $1$ saturation forces $M>0$. Therefore
$ w>1/c, quad q<q+p<1/c<w. $
Eliminating the actual resident shifts gives
$ (1+d g+e i g)v=(1+d g)(h+j w)+i f>0, \
 (1+d g)X=d f+e v>0. $
Hence $v,X>0$.

The retained weak inequality $g_5(C)<=0$ gives the exact comparisons
$ g_5(C)=k Z_0+l v+w-k, \
 Delta:=k-(l v+w)=-g_5(C)+k Z_0>=0, \
 L_C:=(k/D_0)g_0(C)
 =q X+p v+w-frac(g_5(C),D_0)>=L_0, \
 L_0:=q X+p v+w>0. $ <eq-profile-4e-terminal-averages>
This keeps support $29$'s physical species $0$ population and the missing species $5$ at supports $28,29$.

Define algebraic comparison expressions
$ k_0=l v+w, quad t_0=(l i g-k_0)/(1+l J), \
 V_0=(i g+J k_0)/(1+l J), \
 K_0=1+d g-d c f t_0+e V_0, quad I_0=q+t_0-p V_0. $
No new physical equilibrium is claimed for these expressions. The actual face $58$ rates are $K=g_2(58)$ and $I=-(k/D_0)g_0(58)$. Literal face equations give
$ K=K_0+(d c f+e J)Delta/(1+l J)>=K_0, \
 I=I_0-(1+p J)Delta/(1+l J)<=I_0. $ <eq-profile-4e-actual-comparison>
The other source and middle populations have species $0$ resident. Since $L_C>0$, row $0$ saturation forces $I>0$, and therefore $I_0>0$.

== A finite affine endpoint comparison

Keep $r=c q$, $z=c p$ in both sectors, and put
$ N=h+i f+alpha, quad x=1+X, quad L_h=c L_0=r X+z v+1+M>1. $
Then $J=c N$ and
$ G_B=1+i g+N(r+z), quad E=e-1-d[g+f(r+z)]. $
After multiplication by the positive denominator $1+l J$, the comparison expressions are affine in $l$:
$ (1+l J)K_0=K_c+l c K_h, \
 K_c=1+d g+d c f w+e i g+e J w>0, \
 K_h=N x+d[(h+alpha)g x+alpha f M]>d alpha f M, \
 (1+l J)I_0=I_c+l I_h, \
 I_c=q-w-p i g-p J w<0, \
 I_h=N(r-z v)+i g-v. $ <eq-profile-4e-affine>
The simplification of $K_h$ uses exactly the resident equations $u=g X-f$, $v=h-i u+j w$, and $e v=X+d u$.

In particular $K_0>0$. Since $K>=K_0>0$, row $2$ saturation forces $E>0$. Since $I_0>0$ and $I_c<0$, we also have $I_h>0$. The key endpoint difference is
$ G_B-I_h=(1+v)(1+N z)>0. $ <eq-profile-4e-endpoint-gap>
As $E<e<d f$ and $L_h>1$, the displayed bound on $K_h$ implies
$ K_h L_h>alpha E M. $ <eq-profile-4e-K-gap>
All these conclusions were obtained before using the remaining source-ratio bound.

== A necessary terminal bound compensates source fifty-three

Only the source sector containing $53$ requires this step. Write
$ T=h+alpha, quad N=T+i f, quad Q=1+d g+e i g, \
 overline(v)=(N+d g T)/Q, quad overline(u)=(e g T-f)/Q. $
The terminal resident equations give
$ v=overline(v)+alpha(1+d g)M/Q>overline(v)>0, \
 overline(v)=T-i overline(u). $
These barred quantities are algebraic expressions; their physical feasibility is not assumed. Since $I_h>0$,
$ overline(I):=N r+i g-(1+N z)overline(v)>I_h>0. $
Physical $43$ gives $r<1$ and $f r+g<1$. If $overline(u)<=-1$, then $overline(v)>=T+i>0$, and consequently
$ overline(I)<=N r+i g-overline(v)
 <=-(1-r)T+i(f r+g-1)<0, $
a contradiction. Therefore $overline(u)>-1$, and expansion yields
$ F=f-1-g s<e g(1+i+T). $ <eq-profile-4e-forced-f>

#block(breakable: false)[
The actual mean row $3$ gives $gamma<=(F-g e beta)/f$. Thus
$ alpha G_A-U_A
 =alpha+1+h+i-(alpha+h)gamma-beta \
 >=C_0+C_1 beta, \
 C_0=1+i+T P_0/f>0, quad C_1=T g e/f-1. $
]
If $C_1>=0$, the source ratio is strictly positive. If $C_1<0$, use $beta<=beta_(53)$ and the exact endpoint identity
$ f D_s (C_0+C_1 beta_(53)) \
 =alpha f[r(d+e i)+z i]
 +alpha T[r e+z(1+d g)] \
 quad +alpha P_0-h F+T g e(1+i+h). $
The necessary bound #link(<eq-profile-4e-forced-f>)[on the coefficient $f$] gives
$ -h F+T g e(1+i+h) \
 >g e[T(1+i+h)-h(1+i+T)] \
 =alpha g e(1+i)>0. $
Every other term is positive as well. Hence
$ alpha G_A>U_A $
in both branches, including $C_1=0$. Together with #link(<eq-profile-4e-source-simple>)[the first source comparison], this proves the same strict ratio throughout all $77$ local families.

== The actual four-row contradiction and verification

All factors in the preceding comparisons are now positive. Combining #link(<eq-profile-4e-endpoint-gap>)[the endpoint gain difference], #link(<eq-profile-4e-K-gap>)[the terminal product bound], and $alpha G_A>U_A$ gives
$ G_A G_B K_h L_h>U_A E I_h M. $
Moreover the constant coefficient in the affine difference is strictly positive. Explicitly,
$ (1+l J)[G_A G_B K_0 L_0-U_A E I_0 M] \
 =G_A G_B K_c L_0-U_A E I_c M \
 quad +l[G_A G_B K_h L_h-U_A E I_h M]>0. $
This is a pointwise finite-parameter argument: both displayed coefficients are positive on the actual domain, even though some of their symbols depend on $l$. No extrapolated physical equilibrium at an infinite endpoint is used.

The actual comparisons $K>=K_0$, $L_C>=L_0$ and $I<=I_0$ therefore imply
$ G_A G_B K L_C>U_A E I M. $
For positive block masses $a_A,a_B,a_D,a_C$, saturation in rows $4,2,0,1$ respectively would require
$ G_B a_B<=U_A a_A, quad K a_D<=E a_B, \
 L_C a_C<=I a_D, quad G_A a_A<=M a_C. $
Multiplication cancels the four positive masses and gives the reverse product inequality. This contradiction proves the local theorem, including every weak mean-growth boundary.

The standard-library helper checks $110$ exact integer-polynomial identities from the literal canonical matrix and admits exactly $77$ reviewed families with positive selected residents. Independent reviews reconstructed all three proof sectors. Its guard audit accepted all $77$ families and rejected $1,618$ deleted resident flags, $426$ deleted scope flags, $1,001$ malformed or wrong-key fixtures, and five unproved nearby families.

Fresh coverage has $8$ roots and $20$ obligations: $12$ analytic applications and $8$ arithmetic refutations replayed by Z3 and proof-checking cvc5. Three solver controls passed and dependencies were unchanged. The written sign proof and global dynamical bridge retain separate verification status; no end-to-end Lean classification is claimed.
