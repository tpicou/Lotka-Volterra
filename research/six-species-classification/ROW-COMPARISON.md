# Conditional comparison of two per-capita equations

Let \(f_i(x)=r_i+\sum_k A_{ik}x_k\), and fix two distinct species \(i,j\). Suppose there are positive numbers \(u,v\) for which

\[
ur_i-vr_j>0,\qquad u A_{ik}-v A_{jk}\ge0\quad(k\ne i).
\]

For any positive trajectory, let \(L=u\log x_i-v\log x_j\). Once its coordinates are bounded above by \(M\), its derivative satisfies \(L'\ge ur_i-vr_j-Kx_i\), with \(K=\max(0,vA_{ji}-uA_{ii})\). Choose \(c>0\) so that \(KcM^{v/u}<(ur_i-vr_j)/2\). While \(x_i\le c x_j^{v/u}\) this derivative is uniformly positive. The trajectory therefore eventually enters the closed region \(x_i\ge c x_j^{v/u}\) and remains there. Within it any support containing \(j\) also contains \(i\).

In a fixed realization, all finitely many tested comparisons that satisfy the displayed inequalities give simultaneous absorbing regions. Their intersection is positively invariant in a common compact absorbing set. If its boundary support graph is acyclic, the restricted-domain face induction and the mean-growth test prove permanence. This argument uses strict offset inequalities throughout, so it requires no conclusion at an offset tie. Each actual comparison can be transferred back through normalization: a positive coordinate change multiplies each column difference by a positive number, and a positive rescaling of a row can be absorbed in \(u\) or \(v\). [Restricted-domain argument](SHARED-DRIVER.md), [face induction](WEAK-GRAPH.md)

The test tries \(u=v=1\) in normalized coordinates. For each input column \(k\) where the two normalized row entries have the same nonzero sign, it also tries \(u=|A_{jk}|\), \(v=|A_{ik}|\). This choice cancels that column. For a proposed cycle with some support containing \(j\) and missing \(i\), its compatibility with every true comparison requires

\[
\left[\bigwedge_{k\ne i}(uA_{ik}-vA_{jk}\ge0)\right]\implies ur_i-vr_j\le0 .
\]

The coefficients \(u,v\) are positive gain monomials. Each conditional coefficient comparison is multiplied by a positive resident anchor coordinate to make its expression linear in the lifted moment variables. The offset inequality uses the anchored expansions of \(r_i\) and \(r_j\). This simultaneous relaxation contains every genuine parameter assignment. The table records only formulas rejected by both real-arithmetic solvers. [Generator](itinerary_pivots.py), [certificate rows](invasion-shared.tsv)
## Comparing one species with several resident rows

Let \(S\) be a feasible support and \(i\notin S\). Suppose there are weights \(d_j\ge0\) for \(j\in S\) such that
\[
 \delta=r_i-\sum_{j\in S}d_j r_j>0,\qquad
 a_{ik}-\sum_{j\in S}d_j a_{jk}\ge0\quad(k\ne i).
\]
On the uniform compact absorbing set, the quantity \(L=\log x_i-\sum_{j\in S}d_j\log x_j\) satisfies \(\dot L\ge\delta-Kx_i\) for a finite \(K\ge0\). If all densities are at most \(B\ge1\), then \(x_i\le e^L B^{\sum d_j}\). Choose a fixed \(L_0\) such that \(\dot L\ge\delta/2\) when \(L\le L_0\). Each positive trajectory enters the closed region \(x_i\ge e^{L_0}\prod_{j:d_j>0}x_j^{d_j}\) and remains there. This region contains no point with support \(S\).

The coefficients can be found by minimizing \(f_i(y)\) subject to \(y\ge0,\ y_i=0,\ f_j(y)\ge0\) for \(j\in S\). The feasible equilibrium on \(S\) is an admissible point. If the minimum is strictly positive, a dual optimal solution gives the displayed weights. The certificate only needs the sufficient displayed inequalities, and checks them directly at explicitly enumerated bases.

The comparison transfers to the original differential equations after the gain normalization. If the normalized rates have the form \(\widetilde f_j(y)=b_j f_j(Cy)\) with positive \(b_j\) and a positive diagonal matrix \(C\), replace a normalized weight \(d_j\) by \(d_j b_j/b_i\). The strict offset and the required coefficient signs then hold in the original coordinates.

Set \(M=-A\), choose \(T\subseteq S\) and \(K\subseteq\{1,\ldots,n\}\setminus\{i\}\) of equal size, and write \(D=\det M_{T,K}\). At \(D\ne0\), choose \(d_T^\top=M_{iK}M_{T,K}^{-1}\) and set the other weights to zero. For \(j\in T\) the numerator of \(d_j\) is the determinant of \(M_{T,K}\) with row \(j\) replaced by row \(i\) on the same columns. Put \(E_k=\det M_{T+i,K+k}\), appending the row and column in the indicated order. The external coefficient inequalities become \(E_k/D\le0\) for \(k\ne i\). At the positive interior equilibrium \(z\), the constant difference is \(\delta=\sum_k E_k z_k/D\). These are exact identities by elimination. An expansion at any feasible support uses \(r=M_{\cdot A}y_A+\lambda^A\) in the same formula \(D\delta=Dr_i-\sum_{j\in T}(Dd_j)r_j\).

The linear query replaces each gain monomial times a source coordinate by a real variable with the coordinate's known sign. It imposes the necessary cycle signs and requires that none of the cycle supports be removed by the displayed inequalities. A genuine cycle in the intersection of the absorbing regions supplies an assignment to every queried variable. Unsatisfiability therefore excludes this cycle, including equality cases in the coefficient and weight constraints. The finite intersection of these invariant regions absorbs every positive trajectory. If all its cycles are excluded, the restricted-face induction gives permanence. [Restricted-face argument](SHARED-DRIVER.md), [determinant and SMT generator](row_dual.py), [dual-solver replay](check_row_duals.py)

### A group of absent species

The `joint/` proof records name candidate cycles by their zero-based indices in a fresh literal enumeration. For each named cycle the solver uses both the interior equilibrium and every resident equilibrium on the cycle as coordinate systems. The bordered numerator \(d_S\lambda_i(S)\) is the same scalar in all these coordinates. The signed offset \(\pm(Dr_i-\sum_j (Dd_j)r_j)\) is also independent of the anchor. A determinant sign tested using a positive anchor coordinate has the same truth value in each system. The query equates these corresponding quantities and tests all applicable group comparisons. Every genuine realized cycle would satisfy the joint constraints simultaneously. Both solvers must return unsatisfiable for each named index. The verifier then uses growth comparisons, exact polynomial elimination and portfolio repulsion on any remaining cycles. [Joint query](row_dual.py) · [Dual-solver replay](check_row_duals.py)

Take a nonempty group \(I\) disjoint from \(S\). For each \(i\in I\), choose its own nonnegative weights \(d^i_j\) on \(S\), with positive offset \(\delta_i\). It suffices that \(a_{ik}-\sum_jd^i_j a_{jk}\ge0\) for \(k\notin I\). Set \(L_i=\log x_i-\sum_jd^i_j\log x_j\) and \(W=\sum_{i\in I}e^{L_i}\). On the absorbing box every \(x_i\) for \(i\in I\) is at most \(B^{\sum d^i_j}W\). Consequently, for some fixed \(c>0\), when \(W\le c\) each \(\dot L_i\ge\min_{h\in I}\delta_h/2\). Then \(\dot W\ge W\min_h\delta_h/2\), so \(W\ge c\) absorbs every positive trajectory and is forward invariant on that box. Multiplying this inequality by \(\prod_{j\in S}x_j^{D_j}\), with \(D_j=\max_{i\in I}d^i_j\), gives a closed population inequality using only nonnegative powers. It excludes support \(S\). The determinant computation tests each species' offset and weight signs separately and restricts the external coefficient guards to \(k\notin I\).
