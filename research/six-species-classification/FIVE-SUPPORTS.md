# A guarded five-support exclusion for the eleven-interaction 66a90 class

For the canonical signed pattern `66a908420:602008020`, consider the five
supports

\[
\mathcal S=\{12,28,41,49,50\}
 =\{\{3,4\},\{3,4,5\},\{1,4,6\},\{1,5,6\},\{2,5,6\}\}.
\]

Assume a positive full equilibrium and a positive resident equilibrium on
each selected support. Write \(\lambda_i(S)\) for species \(i\)'s growth
rate at that equilibrium. Under the five additional sign assumptions

\[
\lambda_1(50)>0,\quad \lambda_3(41)>0,\quad
\lambda_4(49)>0,\quad \lambda_6(28)>0,\qquad
\lambda_2(49)\le0,                                      \tag{1}
\]

there is **no positive saturated mixture**: no strictly positive weights on
these five supports can have coordinatewise nonpositive mean growth.
In fact, nonpositive mean growth in just rows 1,3,4,5,6 is impossible;
row 2 is not used in the mixture inequalities.
The weak boundary \(\lambda_2(49)=0\) is included. No sign assumption on
\(\lambda_2(28)\) is needed.

The same conclusion holds on replacing 12 by 14, or on including both 12
and 14, with the same five sign assumptions. The reduction is given below.
This is a conditional exclusion of three selectors. The complete class
certificate must additionally regenerate every root, verify (1) before
using this exclusion, and discharge every other selector. The public
`five_supports.py` applicability guard checks precisely (1), the canonical
pattern, the selected tuple, and its membership in the supplied scope.

**Normalization.** For an original interaction matrix \(A\) and positive
full equilibrium \(z\), put \(y_j=x_j/z_j\) and divide growth row \(i\)
by \(-a_{ii}z_i>0\). This preserves resident supports, growth signs, and
coordinatewise saturation. It is an algebraic normalization, with no
assertion of a common time change of the differential equation. The
normalized matrix and growth vector are

\[
B=\begin{pmatrix}
-1&0&0&0&0&a\\
0&-1&0&0&-b&0\\
0&0&-1&c&0&0\\
0&0&-d&-1&e&-f\\
0&g&0&0&-1&-h\\
-i&0&0&j&k&-1
\end{pmatrix},\qquad
r=(1-a,1+b,1-c,1+d-e+f,1-g+h,1+i-j-k),
\]

where all eleven letters are positive and the full equilibrium is
\(\mathbf1\).

**Exact face formulas.** Put

\[
P=1+ai,\quad Q=1+bg,\quad T=1+cd,\quad
D_{41}=P+jf,\quad D_A=P+kh,\quad D_B=Q+hk,\quad r_5=1-g+h.
\]

The principal determinants \(\det(-B_{SS})\) are respectively
\(T,T,T,D_{41},D_A,D_B\) for 12,14,28,41,49,50; all are positive. In the following table,
divide every resident numerator by the listed denominator. Unlisted
coordinates vanish.

| Support | Denominator | Resident numerators |
|---|---|---|
| 12 | \(T\) | \(x_3:1+c(d-e+f),\ x_4:T-e+f\) |
| 14 | \(T\) | \(x_2:(1+b)T,\ x_3:1+c(d-e+f),\ x_4:T-e+f\) |
| 28 | \(T\) | \(x_3:1+c(d-e+f)+ce r_5,\ x_4:T-e+f+e r_5,\ x_5:T r_5\) |
| 41 | \(D_{41}\) | \(x_1:D_{41}+a[j(d-e)-k],\ x_4:D_{41}+(d-e)P+fk,\ x_6:D_{41}+j(d-e)-k\) |
| 49 | \(D_A\) | \(x_1:D_A-a(j+kg),\ x_5:D_A+hj-gP,\ x_6:D_A-j-kg\) |
| 50 | \(D_B\) | \(x_2:D_B+bh(i-j),\ x_5:D_B-h(i-j),\ x_6:D_B+(i-j)Q\) |

Define the growth numerators

\[
\begin{aligned}
U&=T(1+i-k)+j(f-e),&
V&=U+(kT+je)r_5,\\
F&=D_{41}(1-g)-h[j(d-e)-k],&
G&=D_{41}+c[(d-e)P+fk],\\
H&=(1+d)D_A+e(hj-gP)+f(j+kg),&
J&=D_B+a(i-j)Q,\\
K&=(1+d)D_B-(eh+fQ)(i-j).
\end{aligned}
\]

With the same row denominators, the growth numerators are

| Support | Species 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 12 | \((1-a)T\) | \((1+b)T\) | 0 | 0 | \(r_5T\) | \(U\) |
| 14 | \((1-a)T\) | 0 | 0 | 0 | \([r_5+g(1+b)]T\) | \(U\) |
| 28 | \((1-a)T\) | \((1+b-br_5)T\) | 0 | 0 | 0 | \(V\) |
| 41 | 0 | \((1+b)D_{41}\) | \(G\) | 0 | \(F\) | 0 |
| 49 | 0 | \(D_A-b(hj-gP)\) | \((1-c)D_A\) | \(H\) | 0 | 0 |
| 50 | \(J\) | 0 | \((1-c)D_B\) | \(K\) | 0 | 0 |

Substitution into \(r+Bx\) verifies every entry. The determinants establish
uniqueness of each face equilibrium.

**Eliminating the weights.** Suppose a positive saturated mixture exists.
Scale its weights at supports \(12,28,41,49,50\) to \((1,t,v,s,z)\).
Feasibility at 28 gives \(r_5>0\). The four strict signs in (1) give
\(J,G,H,V>0\). Saturation in rows 1,3,4,5,6 therefore forces

\[
a>1,\quad c>1,\quad K<0,\quad F<0,\quad U<0.           \tag{2}
\]

Set

\[
\alpha=-U/V,\quad \beta=r_5D_{41}/(-F),\quad
\gamma=(a-1)D_B/J,\quad \eta=(-K)D_A/(H D_B).
\]

All are positive. Rows 6,5,1,4 respectively give
\(t\le\alpha\), \(v\ge\beta\), \(z\le\gamma(1+t)\),
and \(s\le\eta z\). Row 3 consequently implies

\[
\frac{G r_5}{-F}\le
(c-1)(1+\eta)\gamma(1+\alpha).
\]

Multiplication by the positive denominator \((-F)HJV\), followed by
cancellation of \(r_5>0\) using \(V-U=(kT+je)r_5\), gives

\[
N:=GHJV+(c-1)(a-1)(H D_B-K D_A)(kT+je)F\le0.           \tag{3}
\]

**An affine reduction.** Introduce

\[
q=e/T>0,\quad p=f/T>0,\quad \delta=p-q,\quad
I=i-j,\quad u=k-1-i-j\delta,\quad v_0=1+c\delta.
\]

Equation (2) and the formula for \(K\) give \(I>0\); likewise
\(u=-U/T>0\). Feasibility at 12 gives \(v_0=x_3(12)>0\).
The weak sign in (1) gives

\[
M:=hj-gP>0,\qquad b\ge b_0:=D_A/M.                    \tag{4}
\]

Write

\[
\begin{aligned}
W&=j+kg,& L&=k+jq,& E&=qM+pW,\\
G_0&=P(1-cq)+p(j+ck),&V_0&=1+i-k+j\delta+Lr_5,\\
H_0&=D_A/c+E,&K_0&=D_B/c-(qh+pQ)I,\\
F_c&=(1-g)P+h(k+j/c),&F_0&=(1-g)p+hq-h/c,\\
L_0&=H_0D_B-K_0D_A.
\end{aligned}
\]

Direct identities give

\[
\begin{gathered}
G=TG_0,\quad V=TV_0,\quad
H=(c-1)D_A/c+TH_0,\quad K=(c-1)D_B/c+TK_0,\quad
F=F_c+TjF_0,\qquad N=T^2(N_0+TN_1),\\
N_0=G_0JV_0(c-1)D_A/c+(c-1)(a-1)L_0L F_c,\\
N_1=G_0JV_0H_0+(c-1)(a-1)L_0L jF_0.                  \tag{5}
\end{gathered}
\]

Here \(H_0>0\), while \(K<0\) implies \(K_0<0\), so \(L_0>0\).
Also

\[
B_0:=k-j+j/c=1+I+u+jv_0/c>0,\qquad
F_c=P+M+hB_0>0.
\]

Thus \(N_0>0\). Equations (3) and (5) force \(N_1<0\), while
\(F<0\) forces \(F_0<0\). Put \(\rho=-F_0>0\). We will prove
\(N_1>0\), a contradiction.

**The value at the lower bound for \(b\).** Put
\(R_1=D_A-aW>0\), the resident numerator of species 1 at 49.
The identities

\[
W+kM+ID_A=iR_1,\qquad W(1+aI)+kM=jR_1
\]

give, at \(b=b_0\),
\(J=hjR_1/M\) and \(L_0=hiR_1E/M\). Hence

\[
N_1(b_0)=\frac{hjR_1}{M}
 \left[G_0V_0H_0-(c-1)(a-1)iEL\rho\right].            \tag{6}
\]

The following strict bounds all have positive factors:

\[
\begin{aligned}
hG_0&=c(pF_c+P\rho)>cP\rho,\\
V_0&=L(h-g)+(1+i+jp)>L(h-g),\\
P(h-g)&=h[(a-1)i+1+I]+M>h(a-1)i>0,\\
H_0&>E>0.
\end{aligned}
\]

Therefore
\(G_0V_0H_0>c(a-1)iL\rho H_0>
(c-1)(a-1)iL\rho E\). This proves \(N_1(b_0)>0\).
No assumption that the threshold itself realizes the original roots is used;
it is an evaluation of the same affine expression with all other
parameters held fixed.

**The slope is positive.** The expression \(N_1\) is affine in \(b\),
and its slope is \(gS\), where

\[
J_b=1+aI,\quad E_2=E+pID_A,\qquad
S=G_0V_0H_0J_b-(c-1)(a-1)jL\rho E_2.
\]

Two exact identities are useful:

\[
\begin{aligned}
iH_0J_b-jE_2&=iD_AJ_b/c+IM(Pq-pk),\\
F_cH_0-\rho kM
 &=\frac{PD_A+PM+hB_0D_A}{c}
   +qM(F_c+kh)\\
 &\hspace{1em}+p[PW+M(j+k)+hB_0W]>0.                 \tag{7}
\end{aligned}
\]

The last strict inequality follows term by term. In addition to the bounds
used in (6), one has \((h-g)J_b/h>(a-1)I\): indeed
\(P(h-g)>h(P-j)\), and

\[
(P-j)J_b-P(a-1)I=P-j+IJ_b>0.
\]

Using these bounds and replacing \(c-1\) by \(c\) in the negative
term gives

\[
\begin{aligned}
S&>cL\left[pF_c(h-g)H_0J_b/h
       +(a-1)\rho(iH_0J_b-jE_2)\right]\\
 &>cLp\left[F_c(h-g)H_0J_b/h-(a-1)\rho IMk\right]\\
 &>cLp(a-1)I(F_cH_0-\rho Mk)>0.
\end{aligned}
\]

The second line drops the strictly positive terms
\((a-1)\rho iD_AJ_b/c\) and \((a-1)\rho IMPq\).
Thus \(N_1\) has positive slope. By (4) and (6),
\(N_1(b)\ge N_1(b_0)>0\), contradicting (3)–(5).
This proves the guarded five-support exclusion.

**Replacing or supplementing 12 by 14.** Support 14 adds resident species 2
to support 12. Species 2 receives no input from species 3 or 4 and has
population \(1+b>0\); it has no effect on their resident equations.
Removing it therefore leaves exactly the positive resident equilibrium on
12. The growth rates in rows 1,3,4,6 are unchanged, while the growth in row 5
decreases by \(g(1+b)>0\). Consequently, replacing positive mass on 14 by
the same mass on 12 preserves nonpositive mean growth in rows 1,3,4,6 and
decreases it in row 5. If both supports were selected, combine their weights.
The resulting five weights remain positive. The sign hypotheses (1) concern
only the other four supports and are unchanged. The preceding contradiction
uses only those five mean-growth rows, so it applies to all three selectors
listed in `five_supports.SUPPORTS`. No claim that 12 belongs to the original
root component is needed for this algebraic replacement.

**Verification boundary.** Running `python -O five_supports.py` verifies
six principal determinants, all 36 resident/growth equations, and 21 further
polynomial identities, including denominator clearing, the affine reduction,
the threshold evaluation, and the slope identities. The implementation uses
the small integer polynomial ring in `exact_polynomials.py`, independently of
the exploratory SymPy computations. The positivity argument above is a
written proof using these identities; it is not presented as an end-to-end
Lean formalization. Root enumeration, exact applicability guards, and the
remaining SMT obligations are separate parts of the complete class replay.
