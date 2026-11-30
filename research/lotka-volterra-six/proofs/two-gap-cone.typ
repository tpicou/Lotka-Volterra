= A two-gap cone exclusion <app-two-gap-cone>

We prove the local exclusion needed for #raw("76c490220:544400200"). Normalize the full positive equilibrium to $bold(1)$ and every diagonal coefficient to $-1$. In displayed coordinates,
$ B=mat(-1,a,0,b,0,0;
 -c,-1,0,0,0,0;
 -d,0,-1,-f,0,0;
 -g,0,h,-1,-i,0;
 t,0,0,j,-1,-k;
 0,0,0,0,l,-1), quad r=-B bold(1), $
where all twelve displayed magnitudes are positive. Displayed coordinate $i$ corresponds to canonical coordinate $(5,0,2,4,3,1)_i$. All indices and support masks are zero based.

The selected communities contain $13,28$, a nonempty source subset of $\{3,7,11\}$ containing $3$ or $11$, and a nonempty terminal subset of $\{56,58\}$. Only families with at most six selected communities are needed; there are seventeen exact families. Assume every selected resident and mixture mass is positive. No additional missing-species growth sign is assumed. We prove that the weighted mean growth cannot be componentwise nonpositive.

== Actual face formulas

Put
$ D_0=1+a c, quad theta=b/D_0, quad q=g+h d, quad L_b=1+h f, \
 D_1=L_b+b q, quad D_2=L_b+i j, quad B_3=1+k l, \
 D_3=B_3+i j, quad D_11=D_0+b g, quad I_0=1+c, quad D=l-1. $
All displayed determinants are strictly positive. For support $13$, define
$ X=(i+a q)/D_1, quad x=1-a+b X=1+delta, \
 y=1+d-d x-f X, quad F=c delta-1, quad G=1+k+j X+t delta. $
Its residents in coordinates $0,2,3$ are $x,y,1+X$. For support $28$, put
$ Y=(q-i k+i t)/D_2, quad n=1+d-f Y, \
 w=1+k-t+j Y, quad H=a-1-b Y, quad J=1-l+l w. $
Its residents in coordinates $2,3,4$ are $n,1+Y,w$. For support $56$, put
$ z=(B_3(g-h)+i t)/D_3, quad w_56=1+(j(g-h)-t)/D_3, \
 v_56=1-l+l w_56, quad K=1-a+b z, quad M=f z-(1+d). $
The residents are $1+z,w_56,v_56$ in coordinates $3,4,5$. Support $58$ has this same resident block and the additional resident $x_1=I_0$.

For the source block, define
$ A_s=1+f+d theta, quad B_v=h-i-1-g theta, \
 E=h A_s-B_v=h f+i+1+q theta>0, \
 s_11=D_0(h-i)/D_11, quad A_11=1+f s_11+d theta s_11. $
The residents at $3$ are $1-theta,1+c theta$; support $7$ additionally has resident $A_s$. At $11$, the residents in coordinates $0,1,3$ are $1-theta s_11,1+c theta s_11,1-s_11$. Set $C_3=j+t theta-1-k$ and $C_11=s_11 j+t theta s_11-1-k$.

The complete growth vectors are
$ 3: (0,0,A_s,-B_v,-C_3,-D), \
 7: (0,0,0,E,-C_3,-D), \
 11: (0,0,A_11,0,-C_11,-D), \
 13: (0,-F,0,0,G,-D), \
 28: (-H,I_0,0,0,0,J), \
 56: (K,I_0,-M,0,0,0), \
 58: (K+a I_0,0,-M,0,0,0). $
These formulas follow from the actual resident equations. The respective principal determinants are $D_0,D_0,D_11,D_1,D_2,D_3,D_3$.

== Source compression and forced signs

The exact identity $1-s_11=-D_0 B_v/D_11$ shows that physical $11$ has $B_v<0$. If $11$ coexisted with either $3$ or $7$, their row-$3$ contribution would be strictly positive and all other selected row-$3$ rates would be zero. Such a mixture is impossible.

In the remaining $3$ with optional $7$ branch, row $3$ forces $B_v>=0$ and bounds the mass ratio by $w_7/w_3<=B_v/E$. Since $E+B_v=h A_s$, the row-$2$ growth per unit total source mass is at least $E/h$. Replace it by this lower bound, which weakens the constraint. Use
$ s=1, quad alpha=E/h, quad C=C_3 $
in this branch. For source $11$, use $s=s_11$, $alpha=A_11$, $C=C_11$; its row-$2$ contribution is exact. Thus in both branches the compressed source has rates $(0,0,alpha,0,-C,-D)$ in the rows used below.

Row $1$ of a saturated mixture forces $F>0$. Hence $delta>0$, $x>1$, and $G>0$. Row $4$ then forces $C>0$. For source $11$, $C=s(j+t theta)-1-k>0$ gives $s>0$, and its physical resident $1-s$ gives $s<1$. For source $3$, $s=1$. In either case the physical source resident gives $0<theta s<1$ and $alpha>0$.

Row $2$ forces $M>0$. The identity
$ f K-b M=f x+b(y+d x)>0 $
then gives $K>0$, and row $0$ forces $H>0$. Consequently $Z=X-Y>0$, since $H=b Z-x$. The exact relation
$ f i k J=D_3 M+n(B_3 L_b+i j)>0 $
uses the actual positive resident $n$ at $28$ and proves $J>0$. Row $5$ now forces $D>0$, so $l>1$.

Put $W=X+s$ and $R=delta+theta s$. Both source modes satisfy
$ alpha=f W+(q R+W)/h>f W, \
 G+C=j W+t R, quad j(Y+s)=w+C+t(1-theta s)>0. $
In particular $Y>-s$ and $1+theta Y>0$. Define $V=z-X$. Physical support $13$ gives
$ f V-M=y+d x=:N>0. $
Thus $V>0$, $K=b V+x$, and
$ K+H=b(Z+V), quad Z K-H V=x(Z+V)>0. $

== Removal of the optional terminal and the exact cone

If support $58$ has mass $omega_58$, replace it by the same mass at $56$, and decrease the $28$ mass by $(a I_0/H)omega_58$. Row $0$ supplies enough mass: its original lower bound is
$ gamma>=(K/H)(omega_56+omega_58)+(a I_0/H)omega_58. $
The new $28$ mass remains strictly positive. Row $0$ is unchanged, row $5$ decreases, and the row-$1$ change is
$ I_0 omega_58(1-a I_0/H)<0, $
because $a I_0-H=D_0(1+theta Y)>0$. Other used rows are unchanged. This is a weighted-column transformation. It assumes neither that the replacement community belongs to the original recurrent component nor that a virtual equilibrium is physical: the resident $56$ block is exactly the actual $58$ block.

Normalize the compressed source mass to $1$. With positive masses $beta,gamma,omega$ at $13,28,56$, respectively, the resulting necessary inequalities are
$ omega>=alpha/M, quad gamma>=K omega/H, \
 F beta>=I_0(gamma+omega), quad G beta<=C, \
 J gamma<=D(1+beta). $
Every divisor has already been proved positive. These inequalities imply both
$ P_1:=alpha G I_0(K+H)-F C H M<=0, \
 P_5:=alpha G J K-D H M(G+C)<=0. $ <eq-two-gap-necessary>
Indeed the first follows by the lower bounds on $gamma,omega$ and the upper bound $beta<=C/G$; the last row gives the second in the same way. We exclude these two gaps together.

== The branch $delta<=1$

Here $F=c delta-1<I_0$. The source compensation is obtained by setting $j'=j+t theta$, $tau=a t/D_0$. Actual equations give
$ C=s j'-(1+k), quad G=1+k+j'X+tau F, $
and direct expansion gives
$ j'(s G-C Z)=(1+k)^2+j'(1+k)X \
 +C w+C t(1+theta Y)+s j' tau F>0. $
Therefore $s G>C Z$, and in particular $b W G>C H$, since $W=X+s>s$ and $H=b Z-x<b Z$.

The exact gap decomposition is
$ P_1=(alpha-f W)G I_0(K+H) \
 +f(I_0-F)W G(K+H) \
 +f F[b W G Z+V(b W G-C H)] \
 +F C H(f V-M)>0. $
Every summand is strictly positive by the previously established signs. This contradicts #link(<eq-two-gap-necessary>)[the necessary cone inequalities].

== The branch $delta>=1$

For this branch normalize $p=g/h$, $e_0=1/h$, $r_0=i/h$, $u=theta s$, and $u_s=1-u$. For source $3$ use $T_b=B_v>=0$; for source $11$ use $T_b=0$. Then $0<u<1$, $R=delta+u$, and the actual source identities read
$ y=p R+e_0(W+T_b), \
 r_0=(p+d)delta+(e_0+f)X=1-p u-e_0(s+T_b), \
 alpha=f W+(p+d)R+e_0 W. $
In particular $r_0>p delta$, $N>p R$, $alpha>f W$, and $alpha>p R$. Since $R>1$ and $y<1$, we also have $p<1$.

Set $Delta=z-Y=V+Z$ and
$ A_0=1-p+e_0 z>0, quad B_0=N+f Z+e_0 Delta>f Z, \
 L_0=r_0-l A_0, quad R_0=r_0-A_0. $
Retaining the actual positive resident $w$ at $28$, its equations and the terminal equation give
$ r_0(w-1)=p+d-(e_0+f)Y, quad B_0=A_0+r_0(w-1), \
 k L_0=r_0 j Delta+B_0, \
 R_0=p u_s-e_0(s+z+T_b), \
 R_0-L_0=D A_0, quad R_0 J-D B_0=w L_0. $
The positive right side of the third identity proves $L_0>0$ before any division by $L_0$. Therefore
$ 0<L_0<R_0<p u_s. $

The exact factor comparison
$ delta R-u_s^2=(delta-1)(delta+1)+u(delta+2-u)>0 $
is strict even at $delta=1$. Consequently
$ r_0 N>p^2 delta R>p^2 u_s^2>R_0^2. $
As $f Delta>N$ and $alpha>f W$, the terminal identity now gives
$ alpha k L_0>alpha r_0 j Delta>j W r_0 N \
 >j W R_0^2>j W R_0 L_0. $
Dividing by $L_0>0$ yields $alpha k>j W R_0$. Also
$ alpha delta>p R delta>R_0 R, $
because $delta>=1>u_s$ and $R_0<p u_s$. Using $G=1+k+j X+t delta$ gives the coupled comparison
$ alpha G>R_0(j W+t R)=R_0(G+C). $

Finally the second gap has the exact decomposition
$ P_5=(alpha G-R_0(G+C))J K \
 +(R_0 J-D B_0)(G+C)K \
 +D(B_0-f Z)(G+C)K \
 +D f(Z K-H V)(G+C) \
 +D H(f V-M)(G+C)>0. $
All five terms are strictly positive. This contradicts #link(<eq-two-gap-necessary>)[the necessary cone inequalities] and completes the seventeen local exclusions, including the weak source boundary $B_v=0$ and the branch interface $delta=1$.

== A positive input from source species $1$

The same seventeen displayed families are excluded for the thirteen-interaction class #raw("7aa462408:582400008"). The displayed-to-canonical permutation is $(5,2,1,4,3,0)$. Add the strictly positive coefficient $B_(2,1)=m>0$ to the matrix above; all twelve original magnitudes remain positive. We derive the changed equations from this literal matrix. The argument also includes $m=0$, but the new dispatcher binds the strict thirteen-interaction key.

All seven principal determinants remain unchanged. Replace the previous formulas by
$ X=(i-h m+a q)/D_1, quad x=1-a+b X=1+delta, \
 y=1-m-d delta-f X, quad Y=(q-h m-i k+i t)/D_2, \
 n=1+d-m-f Y, quad w=1+k-t+j Y, \
 M=f z-(1+d-m), quad N=1+d-m-f X=y+d x, \
 A_s=1+f+(d+m c)theta, \
 E=h A_s-B_v=h f+i+1+(q+h m c)theta, \
 A_11=1+f s+(d+m c)theta s. $
Here $s=s_11$ in the last line. The formulas for $z,w_56,v_56,B_v,s,F,G,H,J,K,C$ are unchanged, evaluated with the new $X,Y$. The growth vectors above retain their forms with these new $A_s,E,A_11,M$, except that the row-$2$ rate at $58$ is now $-M+m I_0$.

The actual source-$11$ relation still excludes mixing that source with $3$ or $7$. In the latter source branch, $E+B_v=h A_s$ again gives the compressed source gain $alpha=E/h$; source $11$ has gain $alpha=A_11$. The sign order matters because the new numerator of $X$ is not visibly positive. Row $1$ first forces $F>0$ and $delta>0$. Then $X=(a+delta)/b>0$; the actual resident $y>0$ further implies $m<1$. Thus $G>0$, row $4$ gives $C>0$, and the source conditions again give $s>0$, $0<theta s<1$, and $alpha>0$.

Row $2$ still forces $M>0$: if $M<=0$, both terminal row-$2$ rates would be nonnegative while the compressed source contributes strictly positively. Direct resident identities give
$ f K-b M=f x+b(y+d x)>0, \
 f i k J=D_3 M+n(B_3 L_b+i j)>0. $
They imply $K,H,J,D>0$ in the same order as before. With $Z=X-Y$ and $V=z-X$, we have $Z>0$ and $f V-M=N>0$. The $58$-to-$56$ transformation additionally decreases row $2$ by $m I_0 omega_58$; its row-$0$, row-$1$, and row-$5$ effects are unchanged. Consequently the same five mean-row inequalities and both necessary gaps remain valid.

The strengthened actual source identity is
$ alpha=f W+(q R+W)/h+m(1+c theta s)>f W. $
The compensation $b W G>C H$ uses the unchanged relations for $G,C,x,H,w$, so the first-gap positive decomposition still proves $P_1>0$ when $delta<=1$.

For $delta>=1$, use $p=g/h$, $e_0=1/h$, $r_0=i/h$, $u=theta s$ and $R=delta+u$ as before. The changed actual identities are
$ y=p R+e_0(W+T_b), \
 r_0=m+(p+d)delta+(e_0+f)X=1-p u-e_0(s+T_b), \
 alpha=f W+(p+d)R+e_0 W+m(1+c u). $
They still imply $r_0>p delta$, $N>p R$, $alpha>f W$, $alpha>p R$ and $p<1$. In particular the positive additional input strengthens the gain comparison without changing the normalized physical-source identity for $y$.

With $A_0=1-p+e_0 z$ and $B_0=N+f Z+e_0 Delta$, the actual middle equation is now
$ r_0(w-1)=p+d-m-(e_0+f)Y, quad B_0=A_0+r_0(w-1). $
The terminal equation is unchanged. It follows exactly that
$ k L_0=r_0 j Delta+B_0, quad R_0=p(1-u)-e_0(s+z+T_b), \
 R_0-L_0=D A_0, quad R_0 J-D B_0=w L_0, $
where $L_0=r_0-l A_0$, $R_0=r_0-A_0$. These prove $0<L_0<R_0<p(1-u)$ before division. The same strict factor comparison gives $r_0 N>R_0^2$, then $alpha k>j W R_0$ and $alpha delta>R_0 R$, and finally $alpha G>R_0(G+C)$. Every term in the five-term second-gap decomposition is positive. Thus $P_5>0$, completing this transfer, including $delta=1$ and the weak source boundary.

== Verification scope

The integer-polynomial verifier checks the 65 actual-face and source-reduction identities and 17 new normalized identities. Independent SymPy reconstruction checks 110 identities from the literal matrix and the two source modes. The positive-source transfer has its own literal-matrix replay with the same counts. Each dispatch audit tests seventeen valid families and rejects 258 missing-resident flags and 103 missing-scope or wrong-key variants. The exact rational realization with $F>I_0$ and $g<h$, which refuted an earlier stronger shortcut, passes thirteen checks of the second-branch argument; its optional coefficient is $m=0$, so it is a boundary regression rather than a strict positive-$m$ example. These checks support the written sign proofs above; complete fresh scanner coverage, solver replays, generic Lean implications, and the global dynamical bridge are separate verification layers.
