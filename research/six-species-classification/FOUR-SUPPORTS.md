# Two four-support exclusions for the eleven-interaction 7258 class

For the canonical signed pattern `7258a0210:125800200`, neither support family

\[
\{17,42,44,52\},\qquad \{17,43,44,52\}
\]

admits a positive saturated mixture of its resident equilibria. Here a support
is its six-bit mask, with species 1 corresponding to the least significant
bit. Thus the first family is
\(\{\{1,5\},\{2,4,6\},\{3,4,6\},\{3,5,6\}\}\); the second replaces
\(\{2,4,6\}\) by \(\{1,2,4,6\}\).

A *positive saturated mixture* means positive weights \(\theta_S\), summing
to one, such that every coordinate of
\(\sum_S\theta_S\lambda(S)\) is nonpositive. Here \(\lambda(S)\) is the
per-capita growth vector at the equilibrium with precisely support \(S\), and
every resident coordinate of that equilibrium is positive. The conclusion
holds for every realization of this sign pattern having a positive full
equilibrium; it requires no additional rooted growth-sign assumptions.

**Normalization.** Write the original system as
\(\dot x_i=x_i(r_i+\sum_j a_{ij}x_j)\), and let \(z>0\) be its full
equilibrium. Set \(y_j=x_j/z_j\), and divide growth row \(i\) by
\(d_i=-a_{ii}z_i>0\). This preserves resident equilibria, their supports,
and the coordinatewise inequalities defining a saturated mixture. It is a
normalization of the algebra used below; no common time reparametrization of
the differential equation is asserted.

The resulting interaction matrix and growth vector are

\[
M=\begin{pmatrix}
-1&0&0&0&-a&0\\
0&-1&0&b&0&0\\
0&0&-1&0&-c&-d\\
0&-e&0&-1&0&f\\
g&0&0&0&-1&h\\
0&0&i&-j&-k&-1
\end{pmatrix},\qquad r=-M\mathbf1,
\]

where all eleven letters are strictly positive. The normalized full
equilibrium is \(\mathbf1\).

**Exact face formulas.** Define

\[
\begin{aligned}
D_0=1+ag,&\quad E=1+be,\quad D_1=E+jf,\\
D_2=1+id+jf,&\quad D_3=1+id+(ic+k)h,\\
q=k-i,&\quad N_1=qE,\quad N_2=ic-je+k,\quad N_3=(ic+k)g+j,\\
X&=D_1+bfq.
\end{aligned}
\]

The positive determinants \(\det(-M_{SS})\) are respectively
\(D_0,D_1,D_1,D_2,D_3\) for \(S=17,42,43,44,52\). The resident
coordinates in the following table are numerators; divide each row by its
listed determinant. Unlisted coordinates are zero.

| Support | Denominator | Nonzero resident numerators |
|---|---|---|
| 17 | \(D_0\) | \(x_1:D_0+ah,\quad x_5:D_0-h\) |
| 42 | \(D_1\) | \(x_2:X,\quad x_4:D_1+fq,\quad x_6:D_1+N_1\) |
| 43 | \(D_1\) | \(x_1:(1+a)D_1,\quad x_2:X,\quad x_4:D_1+fq,\quad x_6:D_1+N_1\) |
| 44 | \(D_2\) | \(x_3:(1+c)D_2-dN_2,\quad x_4:(1+e)D_2+fN_2,\quad x_6:D_2+N_2\) |
| 52 | \(D_3\) | \(x_3:(1+cg)D_3-(ch+d)N_3,\quad x_5:(1-g)D_3+hN_3,\quad x_6:D_3+N_3\) |

For the growth numerators, put

\[
\begin{aligned}
A&=(1+d)D_0+ch,& B&=dN_1-(1+c)D_1,\\
C&=(f-1-e)D_0,& D&=(1+e)D_3+fN_3,\\
E_1&=(1+a)D_1,& E_2&=(1+a)D_2,\\
F&=ahj-D_0(1+id)-(ic+k)h,\\
G&=(1-g)D_1+hN_1,& H&=(g-1)D_2-hN_2,\\
G'&=D_0D_1+hN_1,& L&=(1-i+j)D_0+kh,\\
K&=ED_2+bfN_2
 =D_2+b\bigl(e(1+id)+f(ic+k)\bigr)>0.
\end{aligned}
\]

With the same row denominators as above, the six growth numerators are

| Support | Species 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 17 | 0 | \((1-b)D_0\) | \(A\) | \(-C\) | 0 | \(L\) |
| 42 | \(E_1\) | 0 | \(-B\) | 0 | \(G\) | 0 |
| 43 | 0 | 0 | \(-B\) | 0 | \(G'\) | 0 |
| 44 | \(E_2\) | \(K\) | 0 | 0 | \(-H\) | 0 |
| 52 | \(-F\) | \((1-b)D_3\) | 0 | \(D\) | 0 | 0 |

These formulas follow by substitution into \(r+Mx\); positive determinants
give uniqueness of each face equilibrium.

**Consequences of saturation.** Let \(T\) be either 42 or 43. Replace the
mixture weights by \(\theta_S/\det(-M_{SS})\), and scale them so that
\(v_{17}=1\). Every \(v_S\) is positive, and saturation is unchanged.
Species 3 and 4 give

\[
B>0,\quad C>0,\qquad v_T\ge A/B,\quad v_{52}\le C/D. \tag{1}
\]

Only support 17 omits species 6, so \(L\le0\), which gives \(i>1+j\).
Species 2 gives
\((1-b)(D_0+D_3v_{52})+Kv_{44}\le0\); hence \(b>1\).
Consequently

\[
u=f-1-e>0,\qquad t=i-1-j>0,\qquad q=k-i>0,\qquad w=b-1>0. \tag{2}
\]

Here \(q>0\) follows from \(B>0\). Species 1 forces \(F>0\) in both
families. Resident positivity also supplies \(D_0-h>0\) and
\(D_2+N_2>0\).

**The family containing 42, with \(G>0\).** Species 5 gives
\(H>0\) and \(v_{44}\ge Gv_{42}/H\). Species 1 and (1) therefore imply

\[
DA(E_1H+E_2G)\le FCBH. \tag{3}
\]

The exact identities

\[
E_1H+E_2G=(1+a)hW,\qquad
W=D_2N_1-D_1N_2=iB+jeX
\]

and the strict bound \(F<ahj\) turn (3) into
\(DAW/B<jCH\). Moreover \(X>bfq\) and \(B<dqE\), so
\(eX/B>ebf/(dE)\). Thus saturation would force

\[
R_b=dE(iDA-jCH)+jebfDA<0. \tag{4}
\]

In fact \(R_b>0\). Substitute (2), namely
\(f=1+e+u\), \(i=1+j+t\), \(k=i+q\), and \(b=1+w\).
The following two exact positive-coefficient expansions cover its domain:

* For \(0<g\le1\), set \(g=1/(1+y)\), with \(y\ge0\).
  The polynomial \((1+y)^2R_b\) has **3,571 positive integer coefficients**
  and contains the monomial \(2ej\).
* For \(g\ge1\), set \(g=1+y\), with \(y\ge0\). Since \(G>0\),
  write \(h=yD_1/(qE)+z\), with \(z>0\). The polynomial
  \((qE)^2R_b\) has **16,324 positive integer coefficients** and contains
  the monomial \(2ejq^2\).

All other variables occurring in these monomials are strictly positive.
The displayed monomials remain positive at \(y=0\), so the boundary
\(g=1\) is included. Both clearing factors are positive. This proves
\(R_b>0\), contradicting (4).

**The family containing 42, with \(G\le0\).** Now
\(hqE\le(g-1)D_1\), so \(g>1\). Species 1 and (1), even after dropping
the positive term involving \(v_{44}\), give \(DAE_1\le FCB\).
Using \(E_1>aD_1\) and \(F<ahj\) yields

\[
DAD_1<hjCB. \tag{5}
\]

Put \(U=ic+k>j\). The strict inequalities
\(D>fgU\), \(A>D_0(1+d)\), \(C<fD_0\), and \(B<dqE\)
would turn (5) into

\[
gU(1+d)D_1<hjdqE\le jd(g-1)D_1<jdgD_1.
\]

This contradicts \(U(1+d)>jd\). The first support family is excluded for
both signs of \(G\).

**Replacing 42 by 43.** Support 43 adds resident 1, with population \(1+a\),
to the same resident block on species 2,4,6. Its species-5 growth numerator is
\(G'=G+g(1+a)D_1=D_0D_1+hN_1>0\), while its species-1 growth is zero.
Thus \(H>0\), and the analogue of (3) is

\[
DAE_2G'\le FCBH. \tag{6}
\]

Define

\[
J=D_0D_2+hN_2=(D_0-h)D_2+h(D_2+N_2)>0.
\]

The exact comparison
\(E_2G'-(E_1H+E_2G)=(1+a)D_1J>0\) reduces the case \(G>0\)
to the contradiction (3)–(4). For \(G\le0\), positivity of \(J\) gives
\(H<g(1+a)D_2\). In (6), use this bound, \(F<ahj\),
\(E_2=(1+a)D_2\), and \(G'>agD_1\). The result is again (5), whose
contradiction was proved without assuming \(G>0\). This excludes the second
support family.

**Verification and scope.** Run, from the repository root:

```text
python -O research/six-species-classification/four_supports.py
```

The public checker uses only the Python standard library and exact integer
polynomial arithmetic in `exact_polynomials.py`. It checks the face formulas
and comparison identities, reconstructs both positive expansions, and checks
their coefficient fingerprints. A separate SymPy construction agrees with
every one of the **19,895 coefficients**. The proof above supplies the
inequality implications and the connection to saturated mixtures; neither
floating-point optimization nor a nonlinear solver verdict is used.

The generic weight-elimination step leading to (3), including its specialization
to (6), and the weaker bound \(DAE_1\le FCB\) used before (5) are
formalized in `Maths/SixSpeciesClassification/FourSupportReduction.lean`. The module
compiled with the pinned Lean 4.34.1 toolchain and passed an independent
`leanchecker` kernel replay.

The ten freshly enumerated roots of this sign class are covered in the
continuation archive by seven applications of this lemma and 24 ordinary
SMT obligations. All 22 distinct SMT formulas passed independent Z3 and
cvc5 replay, with cvc5 proof checking enabled. The archived formulas use
ordinary ratio or grouped constraints; exploratory rank constraints were
removed. These checks and the written derivation form an exact certificate
within the paper's established boundary-mixture criterion. This is not a
claim of an end-to-end Lean formalization of the analytic lemma or the
dynamical permanence theorem.
