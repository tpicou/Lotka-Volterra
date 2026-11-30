= Coupled-source proofs with three optional inputs <app-coupled-input-extensions>

The coupled-source method of @app-coupled-sources extends to three independent optional interactions. Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$:
$ B=mat(-1,0,m,0,0,-a;
 0,-1,0,0,b,c;
 0,0,-1,d,0,-e;
 0,0,-f,-1,g,-n;
 0,-h,-o,-i,-1,-j;
 k,0,l,0,0,-1), quad r=-B bold(1). $
Here $a,b,c,d,e,f,g,h,i,j,k,l>0$ and $m,n,o>=0$. The zero and strictly positive choices of $m,n,o$ give eight literal signed profiles. The coefficient relation introduced below does not replace the original assumption $l>0$.

We prove two local theorems. The first selects $41,51,60$, optionally $45$, and either source $22$ with optional $23$ or source $54$. It requires the strict actual rate $g_2 (41)>0$ and covers six exact families. The second replaces the middle block by actual $57$: its three families are $(22,51,57,60)$, $(22,23,51,57,60)$ and $(51,54,57,60)$, with no additional invasion-rate guard. All selected resident coordinates and masses are positive. In either theorem a componentwise nonpositive mean growth vector is impossible. Species and support masks are zero based.

== Face equations and common notation

Set
$ P=1+a k, quad Q=1+b h, quad p=(l+k m)/P, quad F=f+n p. $
Physical support $51$ has $x_5=1-p$, so $0<p<1$. Define
$ E=d-1-e p, quad D=1+d F+e p, quad U=D-d g, \
 C=b-1+c p, quad L=i(F-g)-1-h-j p-o, \
 A_0=i F-j p-o, quad B_0=1+h+i g, \
 G=1+F+g(i+p(c h+j)+o)/Q>0. $
At $41$, the nonresident rates in rows $1,2,4$ are $-C,U,-L$. At $51$, those in rows $2,3$ are $-E,G$.

For optional $45$, put
$ X=U/D, quad H=-L+A_0 X, quad C'=C-c p X. $
Its rates in rows $1,4$ are $-C',H$, and
$ D H=D(1+h)+i g(1+e p)+(j p+o)d g>0. $ <eq-extension-H-positive>
This identity defines a positive algebraic $H$ even when $45$ is absent, without asserting a physical virtual equilibrium.

For actual $57$, put $T=1+i g$ and $v_0=-L/T$. Its residents are
$ x_0=1-m+a p, quad x_3=1+F-g+g v_0, \
 x_4=v_0, quad x_5=1-p, $
and its missing-species rates are
$ g_1 (57)=-C_*, quad C_*=C-b v_0, \
 g_2 (57)=U_*, quad U_*=U+d g v_0. $
Physical $57$ implies $v_0>0$. The identity
$ T(F-g+g v_0)=F+g(h+j p+o)>0 $ <eq-extension-initial57>
proves $U_*>0$ before any terminal sign is inferred.

The principal determinants of $22,23,41,45,51,54,57$ are, respectively,
$ Q, Q, P, P D, P Q, Q(1+e l), P T. $
The determinant of $60$ is
$ 1+d f+e l+d n l+g i+e g i l+d g j l+d g o>0. $
Thus all face formulas used here have positive denominators.

In the theorem for $41$ and optional $45$, the strict guard gives $U>0$; in the $57$ theorem #link(<eq-extension-initial57>)[the initial middle identity] gives $U_*>0$. Mean row $2$ in either case forces $E>0$, hence $d>1$.

== Actual sources and the common positive-row combination

For source $22$ with optional $23$, put $q=1$, $s=e-d$, and let $sigma$ be their total mass. For source $54$, put
$ q=1-x_5 (54)=(k+l d)/(1+e l), \
 s=x_2 (54)-1=(e k-d)/(1+e l)=e q-d. $
The actual source-$54$ coordinates and $d>1$ imply $0<q<1$; its resident row $5$ gives $q=k-l s$. In both source modes the row-$3$ rate is $-W$, where
$ W=f s-n q-1-g(i+q(c h+j)-o s)/Q \
 =(f+g o/Q)s-1-n q-g(i+q(c h+j))/Q. $
Since the selected $51$ mass has strictly positive row-$3$ rate $G$, the mean row forces $W>0$. The second expression, with $q>0$, proves $s>0$ even when $o>0$.

At $22$ and $23$, the respective row-$5$ rates are $1-k+l s$ and $P(1+p s)>0$. Hence their mean row $5$ forces $k>=1+l s$. The source row-$0$ rate at $22$ or $54$ is $1+a q+m s>0$; it is zero at $23$. The mean row-$0$ inequality therefore forces a strictly positive loss at $60$.

Write the actual terminal residents as
$ x_2 (60)=1+u, quad x_3 (60)=1+y, \
 x_4 (60)=1+v, quad x_5 (60)=1+z. $
Its row-$0$ loss and row-$1$ gain are
$ D_0=a z-m u-1, quad R=1+b v+c z. $
The resident equations give
$ l u=k+z, quad d y=u+e z, \
 g v=y+f u+n z, quad h=v+o u+i y+j z. $ <eq-extension-terminal>

One must retain the $m u$ term in $D_0$. The selected middle face, $41$ or $57$, has actual resident
$ x_0=1-m+a p=(P+a l-m)/P>0. $
Thus $a l-m>-P$. Substituting the first of #link(<eq-extension-terminal>)[the terminal resident equations] gives $D_0=(a l-m)u-P$. If $a l-m<0$, physical $u>-1$ implies $(a l-m)u < -(a l-m)<P$; if it is zero, $D_0=-P$. Both contradict $D_0>0$. Consequently $a l-m>0$ and $u>0$.

#block(width: 100%, breakable: false)[
The exact identity
$ k D_0=P(z-p u) $
]
now gives $Z:=z-p u>0$. Hence $z>0$, and #link(<eq-extension-terminal>)[the terminal resident equations] give $y,v>0$. In the branch with $22$ and optional $23$, $l u=k+z>=1+l s+z$ gives $u>s$. In the $54$ branch, $l(u-s)=z+q>0$ gives the same conclusion. Thus
$ q,s,u,y,z,v,Z>0, quad u>s, quad z>p u>p s. $

Let $J=q+p s>0$. The positive combination of actual growth rows $5+k times 0$ has value $P J$ at each source, value $-k D_0=-P Z$ at $60$, and zero at every selected middle face and at $51$. Writing $zeta>0$ for the $60$ mass, it yields
$ J sigma<=Z zeta. $ <eq-extension-source-row>
No source ratio or occupation weight is changed in this operation.

The population identity used by both theorems is
$ d y J-Z E=u q+z s+z(1+e p)+p s d y+p u E>0. $ <eq-extension-population>
It follows directly from $d y=u+e z$ and $s=e q-d$.

== The sector with $41$ and optional $45$

Let $gamma>0$, $delta>=0$ be the $41,45$ masses. Row $4$, together with #link(<eq-extension-H-positive>)[the positive middle-gain identity], gives $H delta<=L gamma$ and $L>=0$. Using the last of #link(<eq-extension-terminal>)[the terminal resident equations],
$ i(F-g-y)=1+v+o(1+u)+j(z+p)+L>0. $
Hence $F>g+y$. The row-$3$ identity can also be written $g v=y+F u+n Z$; therefore $v>u>s$.

Now $R>0$, and row $1$ says $R zeta<=C gamma+C' delta$. Since $X>0$ and $C'<C$, this forces $C>0$. Put $G_Q=Q G$, $W_Q=Q W$. The exact gap is
$ R G_Q-C W_Q=Q[(1+F)R-(F s-1)C] \
 +g i(R+C)+g(c h+j)(p R+q C) \
 +g o(R-C s)+C n J Q. $
Its relevant brackets have positive decompositions:
$ (1+F)R-(F s-1)C \
 =F(1+s)+b[F(v-s)+v+1]+c[F(z-p s)+z+p]>0, \
 R+C=b(1+v)+c(z+p)>0, \
 R-C s=1+s+b(v-s)+c(z-p s)>0. $
All other factors are nonnegative, with the required strictness already present. Thus $R G>C W$.

Since $L=A_0-B_0>=0$ and $B_0>0$, $A_0>0$. Also $U=1+d(F-g)+e p>d y$. The compensated identity
$ D H-A_0 d y=D(1+v)+i(1+e p)(y+g) \
 +j[D z+d p(g+y)]+o[D u+d(g+y)]>0 $
proves the strict bound for the nested middle block. Set $I=C A_0-c p L$. The exact endpoint equation is
$ C H+C' L=X I, quad (C+C' L/H)/U=I/(D H)<C/(d y). $
Indeed $I<=C A_0$ and $D H>A_0 d y>0$; no sign of $I$ or $C'$ is required. At the other endpoint $C/U<C/(d y)$. Affinity on $0<=delta/gamma<=L/H$ therefore gives
$ C gamma+C' delta<C U gamma/(d y). $
When $L=0$, row $4$ gives $delta=0$ and the first endpoint suffices. There is no division by $L$.

With $epsilon>0$ the $51$ mass, the remaining rows give
$ U gamma<=E epsilon, quad G epsilon<=W sigma, \
 R zeta<=C gamma+C' delta. $
Combined with #link(<eq-extension-source-row>)[the source-row inequality] and the strict middle bound, these imply $d y J R G<C E W Z$. But $R G>C W$ and #link(<eq-extension-population>)[the population identity] imply the reverse strict inequality. This proves all six families with $41$ and optional $45$, including zero optional coefficients, $L=0$, and either sign of $C'$.

== The physical $57$ sector

Let $gamma>0$ denote the $57$ mass. The common source and terminal deductions already proved $R>0$; mean row $1$ now forces the actual effective loss $C_*>0$. The remaining rows are
$ U_* gamma<=E epsilon, quad G epsilon<=W sigma, \
 R zeta<=C_* gamma, quad J sigma<=Z zeta. $ <eq-extension57-rows>

Define $eta=F-g+g v_0-y$. Actual $57$ and terminal row $4$ give
$ i eta=1+v-v_0+o(1+u)+j(z+p). $
This equation alone does not establish positivity, because $v-v_0$ has no known sign. Retain terminal row $3$ as well. Their exact combination is
$ (1+i g)eta=(F+g o)(1+u)+n Z+g j(z+p)>0. $
Thus $eta>0$ and
$ U_*=d y+1+e p+d eta>d y. $
Together with #link(<eq-extension-population>)[the population identity], this gives $U_* J>Z E$.

The source comparison must use $C_*$ instead of $C$. By #link(<eq-extension-initial57>)[the initial middle identity], $F-g+g v_0>0$. Terminal row $3$ gives
$ g[v-(1-v_0)u]=y+n Z+u(F-g+g v_0)>0. $
If $v_0<=1$, this and $u>s$ imply $v>(1-v_0)s$; if $v_0>=1$, the same conclusion follows from $v>0$ and $s>0$. The equality $v_0=1$ is included. Therefore
$ R-C_* s=1+s+b[v-(1-v_0)s]+c(z-p s)>0. $
Direct expansion gives
$ R G_Q-C_* W_Q=Q[(1+F)R-(F s-1)C_*] \
 +g i(R+C_*)+g(c h+j)(p R+q C_*) \
 +g o(R-C_* s)+C_* n J Q. $
Its first bracket is $F(R-C_* s)+R+C_*>0$, and every other term is nonnegative. Hence $R G>C_* W$. Multiplying this inequality by $U_* J>Z E$ contradicts the product of #link(<eq-extension57-rows>)[the four mean-row inequalities],
$ J U_* R G<=Z E C_* W. $
This proves all three actual-$57$ families throughout the complete nonnegative optional-coefficient domain.

== Incompatible middle selections

Physical $57$ has $L<0$, so $g_4 (41)=-L>0$. The #link(<eq-extension-H-positive>)[positive middle-gain identity] also gives $g_4 (45)>0$ whenever $45$ is selected. Every other member of $\{22,23,41,45,51,54,57,60\}$ has resident species $4$ and zero row-$4$ rate. Therefore any selected subset of this set containing $57$ and at least one of $41,45$ is immediately incompatible with a nonpositive mean growth vector. This is a separate sign exclusion and requires neither of the product-family shapes above.

== A positive input from species $0$ to species $4$

There is a complementary extension when $m=0$: add $B_(4,0)=t>0$ and retain $n,o>=0$. Set $p=l/P$, $F=f+n p$, and $j_b=j+a t$. The positive row combination $g_4+t g_0$ removes the new $x_0$ term and has the preceding row-$4$ form with $j$ replaced by $j_b$. Since row $0$ is resident at $41,45,51,57$, their formulas above hold with this replacement. Both main families and the incompatible middle selections remain excluded. We now verify the source and terminal steps, which do change.

The quantities
$ E=d-1-e p, quad D=1+d F+e p, quad U=D-d g, \
 C=b-1+c p, quad L=i(F-g)-1-h-j_b p-o, \
 A_0=i F-j_b p-o, quad H=-L+A_0 U/D, \
 G=1+F+g(i+p(c h+j_b)+o)/Q $
have the same meanings at the actual middle faces. The guard at $41$, or the actual-$57$ identity
$ (1+i g)(F-g+g v_0)=F+g(h+j_b p+o)>0, $
proves the positive row-$2$ gain before the mean row forces $E>0$ and $d>1$.

Use $q=1,s=e-d$ for $22$ with optional $23$; for $54$ use its actual $q=1-x_5$ and $s=x_2-1=e q-d$. Physical source residents give $s>-1$; for $54$ they give $0<q<1$. The new input need not preserve $s>0$. Instead,
$ e(q-p)=1+s+E>0, quad q>p, quad J=q+p s>q-p>0. $
At $22$ the actual row-$3$ loss is
$ W_t=F s-1-n J-g(i+q(c h+j)-o s-t)/Q. $
At $23$ the loss is smaller by $g t(1+a)/Q>0$, and at $54$ it equals the displayed $W_t$. Therefore the actual source row always gives
$ G epsilon<=W_t sigma, quad W_t>0, $
where $sigma$ is the total source mass. This weakens the source inequality using the larger actual loss; no unrealizable source equilibrium is introduced.

The row-$5$ rates at $22,23$ remain $1-k+l s$ and $P(1+p s)>0$, the latter positive because $s>-1$ and $p<1$. Thus $k>=1+l s$. At $54$, $q=k-l s$ still holds. The source row-$0$ rate at $22$ or $54$ is $1+a q>0$, and it is zero at $23$. Consequently the terminal loss $D_0=a z-1$ is positive, giving $z>0$ and then $u,y,v>0$ from the actual resident equations. In either source branch $u>s$. Also $k D_0=P Z$ gives $Z=z-p u>0$, and the row combination still yields $J sigma<=Z zeta$.

The changed terminal row is
$ h=v+o u+i y+j z+t. $
For the sector with $41$ and optional $45$, mean row $4$ still gives $L>=0$ and $H delta<=L gamma$. The actual equations now give
$ i(F-g-y)=1+v+o(1+u)+j(z+p)+t(1+a p)+L>0, $
so $F>g+y$, $v>u>s$, and $U>d y$. The strict nested compensation becomes
$ D H-A_0 d y=D(1+v)+i(1+e p)(y+g) \
 +j[D z+d p(g+y)]+o[D u+d(g+y)] \
 +t[D+a d p(g+y)]>0. $
#block(width: 100%, breakable: false)[
The same affine endpoint argument therefore gives $C>0$ and
$ R zeta<=C gamma+C' delta<C U gamma/(d y), \
 C'=C-c p U/D, quad R=1+b v+c z. $
]
It continues to cover $L=0$ and either sign of $C'$. Set $C_*=C,v_0=0$ for this sector.

For the actual-$57$ sector set $C_*=C-b v_0$. Row $1$ gives $C_*>0$. The joint resident compensation is now
$ (1+i g)(F-g+g v_0-y) \
 =(F+g o)(1+u)+n Z+g j(z+p)+g t(1+a p)>0. $
It proves $U_*>d y$ and $F>g(1-v_0)$. The actual terminal row-$3$ identity still gives
$ g[v-(1-v_0)u]=y+n Z+u(F-g+g v_0)>0. $

Both sectors have the strict population comparison
$ d y J-Z E=u(J+p E)+z(1+s)(1+e p)>0. $
This form uses only $s>-1$ and the established positive factors. In particular the proof has not reinstated the earlier, stronger source assumption $s>0$.

It remains to compare the actual source loss. Put $A=R-C_* s$. If $s<0$, then $A>R>1$ directly. If $s>=0$, the preceding population comparisons give $v>(1-v_0)s$: for $v_0<=1$ use $u>s$; for $v_0>=1$ use $v>0$. Therefore in this branch
$ A=1+s+b[v-(1-v_0)s]+c(z-p s)>1. $
The argument deliberately does not assert that population comparison when both $v_0>1$ and $s<0$.

Set $h_0=v+o u+i y+j z$, so $h=h_0+t$, and $Q_0=1+b h_0>0$. The exact source gap is affine in $t$:
$ Q(R G-C_* W_t)=Delta_0+t Delta_1, $
where
$ Delta_0=Q_0[F A+R+C_*]+g i(R+C_*) \
 +g(c h_0+j)(p R+q C_*)+g o A+C_* n J Q_0, \
 Delta_1=b[F A+R+C_*]+b C_* n J \
 +g[p R(c+a)+C_*(c q-1)]. $
The constant term is strictly positive. If $c q>=1$, the slope is positive term by term. If $c q<1$, then $q>p$ implies $c p<1$, and
$ 0<C_*=b(1-v_0)-1+c p<b(1-v_0). $
Thus $v_0<1$. The strict middle comparison gives $b F>g C_*$. Since $A>1$, the rearrangement
$ Delta_1=(b F A-g C_*)+b(R+C_*)+b C_* n J \
 +g[p R(c+a)+C_* c q]>0 $
proves positivity also here. Equality $c q=1$ belongs to the first branch. We have established $R G>C_* W_t$ in the complete coefficient domain.

In the actual-$57$ sector this and $U_* J>d y J>Z E$ contradict the product of the four actual mean-row inequalities. In the sector with $41$ and optional $45$, its compensated row-$1$ bound gives $d y J R G<C E W_t Z$, contradicted by $d y J>Z E$ and $R G>C W_t$. The incompatible-middle argument remains valid because physical $57$ has $L<0$ and the actual $45$ gain has its positive formula with $j_b$.

#block(width: 100%, breakable: false)[
== The sixteen optional choices and verification

Allow the four positions $m,n,o,t$ to be absent or strictly positive. The eight choices with $t=0$ are covered by the first extension, and the four choices with $t>0,m=0$ by the complementary extension, together with their complete finite root replays. The remaining four choices have $m,t>0$ and contain the all-positive directed cycle $0 -> 4 -> 3 -> 2 -> 0$, with edge coefficients $t,g,d,m$. They fail the necessary cycle condition. Thus the complete rule within this fixed optional-interaction template is $m t=0$. Overlapping previously classified family members are counted only once in the census.
]

The primary integer checker reconstructs seven actual faces and checks 86 identities for the first extension; the actual-$57$ checker adds eighteen identities. Independent SymPy checks retain the original coefficient $l$ as independent and derive $p$: they verify 105 identities for the first theorem and fifteen further identities for $57$. The complementary positive-$t$ extension reconstructs eight faces and checks 95 primary identities and 111 independent identities. Its guard audit accepts 44 mapped product or minimal incompatible families and rejects 684 missing-resident flags, 24 missing-$41$ invasion guards and 44 wrong-key controls. The actual-$57$ guard audit separately accepts 24 mapped product families and sixteen minimal incompatible pairs, and rejects 520 missing-resident flags and forty wrong-key controls. Complete class certificates additionally require fresh root coverage and dual-solver replays; the global boundary-dynamical implication retains its separate written proof status.
