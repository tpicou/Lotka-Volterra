= Negative terminal inputs in the two-gap family <app-two-gap-terminal>

The two-gap argument also survives a negative interaction from species 5 into species 3. This extension requires a different proof of the row5 signs and a different strict product comparison. Use the literal matrix
$ B=mat(-1,a,0,b,0,0;
 -c,-1,0,m,0,0;
 -d,0,-1,-f,0,0;
 -g,0,h,-1,-i,-nu;
 t,0,0,j,-1,-k;
 0,0,0,0,l,-1), quad r=-B bold(1), $
where the twelve original magnitudes and $nu$ are positive, and $m>=0$. The profiles $m=0$ and $m>0$ give respectively #raw("6ea518420:4c2418000") and #raw("6eb928420:63828000"). We use the same forty-five source/middle/terminal families as @app-two-gap-feedback, with positive selected residents and masses and the strict guard $g_1(13)<0$.

== Actual face changes and preliminary signs

Keep $D_0,q,L_b,D_1,D_2,B_3$ from @app-two-gap-cone and define
$ b_0=b+a m, quad theta=b_0/D_0, quad D_11=D_0+b_0 g, \
 B_v=h-i-nu-1-g theta, quad E=h f+i+nu+1+q theta, \
 s_11=D_0(h-i-nu)/D_11. $
Sources 3 and 7 have the same residents as @app-two-gap-feedback with this $theta$. Source 11 has residents
$ 1-theta s_11, quad 1-m s_11+c theta s_11, quad 1-s_11. $
Its physical identity $D_11(1-s_11)=-D_0 B_v$ again excludes coexistence with 3 or 7. Compress sources 3 with optional 7 using $s=1$, $alpha=E/h$; for source 11 use $s=s_11$, $alpha=1+f s+d theta s$. The row4 loss is $C=s j+t theta s-1-k$.

The changed middle and terminal quantities are
$ X=(i+nu+a q)/D_1, quad x=1-a+b X=1+delta, \
 y=1+d-d x-f X, quad F=c delta-m X-1=(b c-m)X-D_0, \
 G=1+k+j X+t delta, quad Y=(q+nu-i k+i t)/D_2, \
 n=1+d-f Y, quad w=1+k-t+j Y, quad H=a-1-b Y, \
 J=1-l+l w, quad i_t=i+nu l, quad D_3=B_3+i_t j, \
 z=(B_3(g-h)+i_t t)/D_3, quad w_56=1+(j(g-h)-t)/D_3, \
 v_56=1-l+l w_56, quad K=1-a+b z, quad M=f z-(1+d), \
 I_Y=1+c+m Y, quad I_z=1+c+m z, quad D=l-1. $
The actual resident blocks at 13, 28 and 56 are $(x,y,1+X)$, $(n,1+Y,w)$ and $(1+z,w_56,v_56)$. Support 30 adds resident $I_Y$ at species 1 to the 28 block; support 58 adds $I_z$ to the 56 block. Their growth rows retain exactly the form displayed in @app-two-gap-feedback. All relevant principal determinants are positive.

The guard gives $F>0$, hence $b c>m$, $delta>0$ and $G>0$. Row4 gives $C>0$, so $s>0$, $0<theta s<1$, $alpha>0$ and $h>i+nu$.

If support 57 is selected, write its residents as $x_57,1+zeta,w_57,v_57$. Its actual equations give
$ x_57=1-a+b zeta, quad F_57=(b c-m)zeta-D_0=-g_1(57), \
 D_0(x_57-1)-b_0 zeta=a F_57, \
 i+nu-h=g(x_57-1)+zeta+i w_57+nu v_57. $
If $F_57>=0$, then $zeta>0$ and $x_57-1>0$, contradicting $h>i+nu$. Thus $g_1(57)>0$. Moreover,
$ (1+g b)(X-zeta)=h y+i w_57+nu v_57>0, \
 g_2(57)=y+(d b+f)(X-zeta)>0. $
Deleting the 57 mass decreases its two missing growth rows and leaves all other rows unchanged.

The source identity
$ j(Y+s)=w+C+t(1-theta s)>0 $
gives $Y>-s$, and physical source1 gives
$ I_Y=(1-m s+c theta s)+c(1-theta s)+m(Y+s)>0. $
Row2 forces $M>0$. Since $f K-b M=f x+b(y+d x)>0$, we have $K>0$; also $z>0$ gives $I_z>0$. Row0 then forces $H>0$. Put
$ Z=X-Y>0, quad V=z-X>0, quad N=1+d-f X=y+d x>0. $
The exact comparisons remain
$ H=b Z-x, quad K=b V+x, quad f V-M=N, \
 K+H=b(Z+V), quad Z K-H V=x(Z+V)>0. $

== The lower branch uses four rows only

Suppose $delta<=1$. The joint 30/58 transformation in @app-two-gap-feedback preserves row0, decreases row1, and leaves rows2 and4 unchanged. Its new28 mass is positive because $H>0$ and row0 supplies at least $K omega/H$. Retain only these four rows in this branch; no sign of $J$ or monotonicity of row5 is needed.

The identities
$ I_Y K+I_z H=Gamma(K+H), quad Gamma=1+c+m(a-1)/b, \
 Gamma-F=2+2a m/b+(1-delta)(c-m/b)>0, \
 D_0 delta-b_0 X=a F $
are unchanged. The same four positive summands displayed in @app-two-gap-feedback therefore give $P_1>0$, contradicting the necessary row1 gap. It remains to handle $delta>=1$.

== Recovering the row5 signs before changing the masses

Return to the actual mixture after deleting 57, before transforming 30 or 58. Its row5 inequality is
$ J(gamma_28+eta_30)<=D(omega_s+beta_13), $
where $omega_s>0$ is total source mass and the optional $eta_30$ may be zero. Since $J=l w-D$ and the actual resident $w>0$, the alternative $D<=0$ would make the left side positive and the right side nonpositive. Hence $D>0$ and $l>1$, independently of the sign of $J$.

Normalize
$ p=g/h, quad e=1/h, quad r_i=i/h, quad mu=nu/h, quad r=r_i+mu, \
 u=theta s, quad u_s=1-u, quad R=delta+u, quad W=X+s, quad Delta=z-Y. $
Use $B_t=B_v>=0$ for source 3 and $B_t=0$ for source 11. The actual source identities give
$ y=p R+e(W+B_t), \
 r=(p+d)delta+(e+f)X=1-p u-e(s+B_t), \
 alpha=f W+(p+d)R+e W, quad G+C=j W+t R. $
Thus $r>p delta$, $N>p R$, $alpha>f W$ and $alpha>p R$. Because $R>1$ and $p R<y<1$, we also have $p<1$.

Define
$ A=1-p+e z>0, quad B=N+f Z+e Delta=n+e Delta>0, \
 r_e=r_i+l mu=r+D mu, quad L=r_e-l A, quad R_0=r-A. $
The terminal population equation proves
$ L=r_e v_56>0. $
This uses the actual positive terminal resident, including when only support 58 is occupied. It does not use a sign of $J$. The changed middle and terminal identities are
$ B=A+r(w-1)-mu w=r_i w-R_0, \
 L=l R_0-D r_i, quad R_0 J-D B=w L. $
Hence $R_0=(L+D r_i)/l>0$, and the last identity gives
$ R_0 J=D B+w L>0. $
Therefore $J>0$. The 30/58 transformation now also decreases row5, so the transformed cone must satisfy
$ P_5=alpha G J K-D H M(G+C)<=0. $

== A replacement for the old terminal comparison

The source identity gives
$ R_0=p u_s-e(s+z+B_t)<p u_s. $
As in @app-two-gap-cone,
$ delta R-u_s^2=(delta-1)(delta+1)+u(delta+2-u)>0, \
 r N>p^2 delta R>p^2 u_s^2>R_0^2. $
Also $R>u_s$, so $N>p R>p u_s>R_0$.

The earlier inequality $L<R_0$ need not hold here. Its replacement is the exact positive identity
$ r_e N-R_0 L=(r N-R_0^2)+D(mu(N-R_0)+A R_0)>0. $
The actual terminal/middle equation is
$ k L=r_e j Delta+B+mu J>r_e j Delta. $
Together with $f Delta>N$ and $alpha>f W$, it gives
$ alpha k L>alpha r_e j Delta>j W r_e N>j W R_0 L. $
Since $L>0$, we obtain $alpha k>j W R_0$. Also
$ alpha delta>p R delta>R_0 R, $
because $delta>=1>u_s$. Thus
$ alpha G>R_0(j W+t R)=R_0(G+C). $

The five-term gap decomposition is again strictly positive:
$ P_5=(alpha G-R_0(G+C))J K \
 quad+(R_0 J-D B)(G+C)K \
 quad+D(B-f Z)(G+C)K \
 quad+D f(Z K-H V)(G+C) \
 quad+D H(f V-M)(G+C)>0. $
Indeed $R_0 J-D B=w L>0$, $B-f Z=N+e Delta>0$, $Z K-H V=x(Z+V)>0$, and $f V-M=N>0$. This contradicts the necessary row5 gap and proves the local theorem. The boundaries $B_t=0$, $delta=1$ and $m=0$ are included explicitly.

== Verification scope

The helper verifies eighty-six actual-face and reduction identities and eighteen normalized identities by exact integer-polynomial arithmetic. These include all nine principal determinants, all fifty-four growth equations, the physical terminal identity that proves $L>0$, and the restored strict product gap. The two canonical bindings require the exact selected family, every resident positivity flag and the strict guard $g_1(13)<0$.

Complete fresh-root coverage yields the following class certificates.
#table(columns: (2fr, 0.5fr, 0.5fr, 0.8fr, 1.1fr), align: center,
 table.header([Canonical key], [Arcs], [Roots], [Obligations], [Analytic / arithmetic]),
 raw("6ea518420:4c2418000"), [13], [10], [31], [21 / 10],
 raw("6eb928420:63828000"), [14], [13], [58], [45 / 13])
All twenty-three arithmetic obligations replay with Z3 and independently proof-checking cvc5. Each class replay includes three satisfiability controls. The sixty-six analytic applications use exactly the guarded theorem proved above. The concrete face arguments and existing boundary-dynamical bridge retain their separately stated verification scope; no end-to-end Lean classification is claimed.
