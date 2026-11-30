= A positive feedback extension of the two-gap cone <app-two-gap-feedback>

The two-gap exclusion in @app-two-gap-cone extends to the thirteen-interaction class #raw("7ae850808:a6800008"). Normalize the full positive equilibrium and diagonal as before, and use
$ B=mat(-1,a,0,b,0,0;
 -c,-1,0,m,0,0;
 -d,0,-1,-f,0,0;
 -g,0,h,-1,-i,0;
 t,0,0,j,-1,-k;
 0,0,0,0,l,-1), quad r=-B bold(1). $
All thirteen displayed magnitudes are positive. The displayed-to-canonical permutation is $(4,2,1,5,3,0)$.

The occupied family contains $13,28$, a nonempty source subset of $\{3,7,11\}$ containing $3$ or $11$, a nonempty terminal subset of $\{56,58\}$, and optionally $30$, $57$, or both. With at most six supports there are forty-five exact families. Every selected resident and mixture mass is positive. We additionally require the strict invasion guard $g_1(13)<0$. Under these hypotheses no positive saturated weighting exists.

== Changed source and middle quantities

Retain the actual face notation of @app-two-gap-cone, with
$ D_0=1+a c, quad q=g+h d, quad L_b=1+h f, \
 D_1=L_b+b q, quad D_2=L_b+i j, quad B_3=1+k l, quad D_3=B_3+i j, \
 b_0=b+a m, quad theta=b_0/D_0, quad D_11=D_0+b_0 g. $
For support 13 the residents are $(x,y,1+X)$, where
$ X=(i+a q)/D_1>0, quad x=1-a+b X=1+delta>0, \
 y=1+d-d x-f X>0, quad F=c delta-m X-1=(b c-m)X-D_0, \
 G=1+k+j X+t delta. $
The extra invasion guard is exactly $F>0$.

For supports 28 and 56 define
$ Y=(q-i k+i t)/D_2, quad n=1+d-f Y>0, \
 w=1+k-t+j Y>0, quad H=a-1-b Y, quad J=1-l+l w, \
 z=(B_3(g-h)+i t)/D_3, quad w_56=1+(j(g-h)-t)/D_3>0, \
 v_56=1-l+l w_56>0, quad K=1-a+b z, quad M=f z-(1+d), \
 I_Y=1+c+m Y, quad I_z=1+c+m z, quad D=l-1. $
Their resident blocks are $(n,1+Y,w)$ and $(1+z,w_56,v_56)$, respectively. Support 30 adds the resident $I_Y$ at species 1 to the 28 block; support 58 similarly adds $I_z$ to the 56 block. Their missing growth rows are
$ 28: (-H,I_Y,0,0,0,J), quad 30: (a I_Y-H,0,0,0,0,J), \
 56: (K,I_z,-M,0,0,0), quad 58: (K+a I_z,0,-M,0,0,0). $

At sources 3 and 7 put
$ A_s=1+f+d theta, quad B_v=h-i-1-g theta, \
 E=h A_s-B_v=h f+i+1+q theta>0. $
Source 3 has residents $1-theta$ and $1-m+c theta$; source 7 adds resident $A_s$. At source 11 put $s_11=D_0(h-i)/D_11$; its residents are
$ 1-theta s_11, quad 1-m s_11+c theta s_11, quad 1-s_11. $
Use $s=1$, $alpha=E/h$ for the compressed source 3 with optional 7, and $s=s_11$, $alpha=1+f s+d theta s$ for source 11. Set
$ C=s j+t theta s-1-k. $
The source compression in @app-two-gap-cone applies unchanged: $E+B_v=h A_s$ bounds the row-2 contribution per unit total source mass from below by $E/h$. Physical 11 gives $1-s_11=-D_0 B_v/D_11>0$, so row 3 excludes mixtures of 11 with either 3 or 7.

== The additional support 57 has positive missing growth

The guard $F>0$ gives $b c>m$, $delta>0$ and $G>0$. Row 4 forces $C>0$, hence $s>0$, $0<theta s<1$, $alpha>0$ and $h>i$ in either source mode. These deductions do not use a missing growth sign at support 57.

If 57 is present, write its actual residents as $x_57,1+zeta,w_57,v_57$ on species $0,3,4,5$. Its resident equations imply
$ x_57=1-a+b zeta, quad F_57=(b c-m)zeta-D_0=-g_1(57), \
 D_0(x_57-1)-b_0 zeta=a F_57, \
 i-h=g(x_57-1)+zeta+i w_57. $
If $F_57>=0$, then $zeta>0$ and
$ x_57-1=theta zeta+a F_57/D_0>0, $
contradicting $h>i$ in the last resident equation. Thus $g_1(57)>0$. Comparing its residents with support 13 also gives
$ (1+g b)(X-zeta)=h y+i w_57>0, \
 g_2(57)=y+(d b+f)(X-zeta)>0. $
All other growth rows at 57 are resident and zero. Deleting its mixture mass therefore decreases the total growth componentwise. This step uses its actual resident populations and requires no assertion about a replacement community's recurrent-component membership.

== Simultaneous removal of supports 30 and 58

The source and middle equations give
$ j(Y+s)=w+C+t(1-theta s)>0. $
In particular $Y>-s$, and the physical source1 resident proves
$ I_Y=(1-m s+c theta s)+c(1-theta s)+m(Y+s)>0. $
Row 2 forces $M>0$. The identity
$ f K-b M=f x+b(y+d x)>0 $
gives $K>0$, while $z>(1+d)/f>0$ gives $I_z>0$. If $H<=0$, all row0 contributions are nonnegative and the terminal contribution is strictly positive. Hence $H>0$. The unchanged identity
$ f i k J=D_3 M+n(B_3 L_b+i j)>0 $
proves $J>0$; row5 then gives $D>0$. Finally
$ a I_Y-H=D_0(1+theta Y)>0. $

Let the original masses at 28 and 30 be $gamma_28,eta_30$, and the terminal masses be $omega_56,omega_58$, with zero allowed for an omitted optional support. Row0 implies
$ H gamma_28>=(a I_Y-H)eta_30+K(omega_56+omega_58)+a I_z omega_58. $
Replace them by a 56 mass $omega=omega_56+omega_58$ and a 28 mass
$ gamma=gamma_28-(a I_Y/H-1)eta_30-(a I_z/H)omega_58. $
Then $gamma>=K omega/H>0$, and row0 is unchanged. The row1 change is
$ -I_Y(a I_Y/H-1)eta_30+I_z(1-a I_Y/H)omega_58<=0; $
the row5 change is
$ -J(a I_Y/H)eta_30-J(a I_z/H)omega_58<=0. $
Other used rows are unchanged. The necessary physical resident blocks are retained: 30 shares the 28 block and 58 shares the 56 block.

== The two strict cone gaps

Normalize total compressed source mass to one. The remaining cone satisfies
$ omega>=alpha/M, quad gamma>=K omega/H, \
 F beta>=I_Y gamma+I_z omega, quad G beta<=C, \
 J gamma<=D(1+beta). $
Consequently the two necessary gaps are
$ P_1=alpha G(I_Y K+I_z H)-F C H M<=0, \
 P_5=alpha G J K-D H M(G+C)<=0. $

Put $Gamma=1+c+m(a-1)/b$. The exact identities
$ I_Y K+I_z H=Gamma(K+H), \
 Gamma-F=2+2a m/b+(1-delta)(c-m/b) $
show that $Gamma>F>0$ whenever $delta<=1$. The resident identity
$ D_0 delta-b_0 X=a F $
preserves the source compensation from @app-two-gap-cone, so with $W=X+s$, $Z=X-Y$ and $V=z-X$ we still have $alpha>f W$, $b W G>C H$, and $f V-M>0$. The explicit four-term decomposition is
$ P_1=(alpha-f W)G Gamma(K+H) \
 quad+f(Gamma-F)W G(K+H) \
 quad+f F(b W G Z+V(b W G-C H)) \
 quad+F C H(f V-M)>0. $
This contradicts the first necessary gap.

For $delta>=1$, the second branch of @app-two-gap-cone applies with the changed physical $theta$. To make the transfer explicit, set
$ p=g/h, quad e=1/h, quad r=i/h, quad u=theta s, quad u_s=1-u, \
 R=delta+u, quad W=X+s, quad Delta=z-Y. $
Take $B_t=B_v>=0$ in the source3 branch and $B_t=0$ for source11. The unchanged normalized source identities are
$ y=p R+e(W+B_t), \
 r=(p+d)delta+(e+f)X=1-p u-e(s+B_t), \
 alpha=f W+(p+d)R+e W, quad G+C=j W+t R. $
All physical hypotheses of that branch remain valid, including $0<u<1$, $y>0$, the positive resident $w$ at 28, and the terminal resident equations. Its five-term strict decomposition therefore gives $P_5>0$. The proof of that gap does not use the changed row1 gains $I_Y,I_z$. This contradicts the second necessary gap, completing the exclusion. The weak source boundary $B_t=0$ and the interface $delta=1$ are both included.

== Exact verification and complete coverage

The helper checks eighty-six actual-face and reduction identities, including all nine determinants and fifty-four growth equations, and seventeen normalized identities. An independent SymPy reconstruction checks ninety-two determinant, resident and growth identities directly from the literal matrix. The separate gate audit accepts all forty-five intended families and rejects missing resident hypotheses, the missing strict invasion guard, malformed families and incorrect keys.

Fresh full-root enumeration for this class yields thirteen roots. The complete certificate has fifty-eight obligations: forty-five guarded analytic applications and thirteen arithmetic refutations. All arithmetic obligations replay with Z3 and independently proof-checking cvc5, with three satisfiability controls. This closes this canonical class under the existing boundary-dynamical bridge; it does not claim an end-to-end formalization of that bridge.
