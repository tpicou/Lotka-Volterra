= Combined source and terminal inputs in the two-gap cone <app-source-terminal>

The class #raw("6e9518850:4c1418000") combines the positive-source and negative-terminal extensions. Normalize the full positive equilibrium to $bold(1)$ and the diagonal to $-1$. In displayed coordinates,
$ B=mat(-1,a,0,b,0,0;
  -c,-1,0,0,0,0;
  -d,m,-1,-f,0,0;
  -g,0,h,-1,-i,-nu;
  t,0,0,j,-1,-k;
  0,0,0,0,l,-1), quad r=-B bold(1). $
All fourteen magnitudes are positive. The displayed-to-canonical permutation is $(5,1,0,4,3,2)$. Select $13,28$, a nonempty subset of $56,58$, and a nonempty subset of $3,7,11$ containing $3$ or $11$, with at most six supports. All occupied residents and masses are positive. There are seventeen such families, with no additional invasion-sign guard.

== Actual populations and growth

Put
$ D_0=1+a c, quad theta=b/D_0, quad q=g+h d, quad L_b=1+h f, $
$ D_1=L_b+b q, quad D_2=L_b+i j, quad B_3=1+k l, $
$ i_t=i+nu l, quad D_3=B_3+i_t j, quad D_11=D_0+b g, quad I_0=1+c. $
At 13, the actual residents are $(x,y,1+X)$, where
$ X=(i+nu-h m+a q)/D_1, quad x=1-a+b X=1+delta, $
$ y=1-m-d delta-f X, quad F=c delta-1, quad G=1+k+j X+t delta. $
At 28, they are $(n,1+Y,w)$, where
$ Y=(q-h m+nu-i k+i t)/D_2, quad n=1+d-m-f Y, $
$ w=1+k-t+j Y, quad H=a-1-b Y, quad J=1-l+l w. $
At 56, they are $(1+z,w_56,v_56)$, where
$ z=(B_3(g-h)+i_t t)/D_3, quad w_56=1+(j(g-h)-t)/D_3, $
$ v_56=1-l+l w_56, quad K=1-a+b z, quad M=f z-(1+d-m). $
Face58 adds resident1 equal to $I_0$. Its row2 growth is $-M+m I_0$; this changed term must be retained.

For source3, set
$ A_s=1+f+(d+m c)theta, quad B_v=h-i-nu-1-g theta, quad E=h A_s-B_v, $
$ C_3=j+t theta-1-k, quad D=l-1. $
Its residents are $(1-theta,1+c theta)$; source7 adds resident2 equal to $A_s$. Source11 has residents $(1-theta s_11,1+c theta s_11,1-s_11)$, with
$ s_11=D_0(h-i-nu)/D_11, quad A_11=1+f s_11+(d+m c)theta s_11, $
$ C_11=s_11(j+t theta)-1-k. $
The complete growth table is
#table(columns: 7, align: center,
 table.header([Support], [Row0], [Row1], [Row2], [Row3], [Row4], [Row5]),
 $3$, $0$, $0$, $A_s$, $-B_v$, $-C_3$, $-D$,
 $7$, $0$, $0$, $0$, $E$, $-C_3$, $-D$,
 $11$, $0$, $0$, $A_11$, $0$, $-C_11$, $-D$,
 $13$, $0$, $-F$, $0$, $0$, $G$, $-D$,
 $28$, $-H$, $I_0$, $0$, $0$, $0$, $J$,
 $56$, $K$, $I_0$, $-M$, $0$, $0$, $0$,
 $58$, $K+a I_0$, $0$, $-M+m I_0$, $0$, $0$, $0$)
The seven principal determinants are $D_0,D_0,D_11,D_1,D_2,D_3,D_3$, all positive.

== Source compression and sign order

Physical11 gives $D_11(1-s_11)=-D_0 B_v>0$, so row3 excludes 11 together with either3 or7. For source3 with optional7, row3 gives $B_v>=0$, and $E+B_v=h A_s$ bounds its row2 gain per unit total source mass below by $alpha=E/h$. Use $s=1,C=C_3$ in this alternative. For11 alone use $s=s_11,C=C_11,alpha=A_11$.

Row1 forces $F>0$, hence $delta>0$, $X>0$ and $G>0$. The actual13 resident gives $m<1$. Row4 forces $C>0$, and the source residents give $s>0$, $0<theta s<1$ and $alpha>0$. In both alternatives $h>i+nu$.
Row2 forces $M>0$, since otherwise both terminal rates there are nonnegative. The identities
$ N=1+d-m-f X=y+d x>0, quad f(z-X)=M+N>0, $
$ f K-b M=f x+b(y+d x)>0 $
give $V=z-X>0$, $K>0$ and $z>0$. Row0 forces $H>0$. Thus $Z=X-Y>0$ and
$ K=b V+x, quad H=b Z-x, quad K+H=b(Z+V), quad Z K-H V=x(Z+V)>0. $
Also
$ j(Y+s)=w+C+t(1-theta s)>0, quad a I_0-H=D_0(1+theta Y)>0. $
Before changing terminal masses, row5 gives $J beta_28<=D(beta_s+beta_13)$. If $D<=0$, the actual $w>0$ would imply $J=l w-D>0$, a contradiction. Therefore $D>0$, without assuming $J>0$.

== The lower branch

For $delta<=1$, replace58 mass by56 and subtract $(a I_0/H)$ times that mass from the28 mass. Row0 ensures that the remaining28 mass is positive. The change preserves row0, decreases row1, additionally decreases row2 by $m I_0$ times the replaced mass, and preserves row4. Row5 is not used in this branch.
Set $W=X+s$ and $R=delta+theta s$. The actual source identity is
$ alpha=f W+(q R+W)/h+m(1+c theta s)>f W. $
With $j'=j+t theta$ and $tau=a t/D_0$, we have
$ D_0 delta-b X=a F, quad C=s j'-1-k, quad G=1+k+j'X+tau F. $
The exact identity
$ j'(s G-C Z)=(1+k)^2+j'(1+k)X+C w+C t(1+theta Y)+s j'tau F>0 $
gives $b W G-C H>0$. Since $F<I_0$, the necessary gap from rows0,1,2,4 has the strictly positive decomposition
$ alpha G I_0(K+H)-F C H M \
 =(alpha-f W)G I_0(K+H)+f(I_0-F)W G(K+H) \
 quad +f F(b W G Z+V(b W G-C H))+F C H(f V-M)>0. $
This contradicts saturation.

== The upper branch

For $delta>=1$, set
$ p=g/h, quad e=1/h, quad r_i=i/h, quad mu=nu/h, quad r=r_i+mu, $
$ u=theta s, quad u_s=1-u, quad R=delta+u, quad W=X+s, quad Delta=z-Y. $
Use $B_t=B_v>=0$ in the source3 alternative and $B_t=0$ for11. The changed source equations are
$ y=p R+e(W+B_t), $
$ r=m+(p+d)delta+(e+f)X=1-p u-e(s+B_t), $
$ alpha=f W+(p+d)R+e W+m(1+c u). $
They imply $r>p delta$, $N>p R$, $alpha>f W$ and $alpha>p R$. Also $R>1$ and $p R<y<1$, so $p<1$.

Define
$ A=1-p+e z>0, quad B=N+f Z+e Delta=n+e Delta>0, $
$ r_e=r_i+l mu=r+D mu, quad L=r_e-l A, quad R_0=r-A. $
The actual resident gives $L=r_e v_56>0$. The exact middle and terminal equations are
$ r_i (w-1)=p+d-m+mu-(e+f)Y, $
$ B=r_i w-R_0, quad L=l R_0-D r_i, quad R_0 J-D B=w L. $
Thus $R_0>0$ and then $J>0$. The58 replacement now also decreases row5. Saturation would require
$ P_5=alpha G J K-D H M(G+C)<=0. $

But $0<R_0=p u_s-e(s+z+B_t)<p u_s$, and
$ delta R-u_s^2=(delta-1)(delta+1)+u(delta+2-u)>0. $
Consequently $r N>p^2 delta R>p^2u_s^2>R_0^2$ and $N>p R>p u_s>R_0$. The needed replacement for the unavailable inequality $L<R_0$ is
$ r_e N-R_0 L=(r N-R_0^2)+D(mu(N-R_0)+A R_0)>0. $
The terminal equation $k L=r_e j Delta+B+mu J$ and $f Delta>N$ imply
$ alpha k L>alpha r_e j Delta>j W r_e N>j W R_0 L, $
so $alpha k>j W R_0$. Also $alpha delta>p R delta>R_0 R$. Since $G+C=j W+t R$, these inequalities yield $alpha G>R_0(G+C)$. Finally
$ P_5=(alpha G-R_0(G+C))J K+(R_0 J-D B)(G+C)K \
 quad +D(B-f Z)(G+C)K+D f(Z K-H V)(G+C) \
 quad +D H(f V-M)(G+C)>0. $
Every factor has already been proved positive. This contradicts saturation, including both the weak source boundary $B_t=0$ and the branch interface $delta=1$.

== Verification

The helper checks 65 concrete and 18 normalized polynomial identities. Independent reconstruction from the literal matrix verifies 127 identities and all seventeen gates, rejecting 667 malformed controls. Complete fresh coverage has ten roots and 31 obligations: 21 analytic applications and ten arithmetic refutations checked by Z3 and proof-checking cvc5. The argument is a written mathematical proof with exact verification, not a new end-to-end Lean theorem.
