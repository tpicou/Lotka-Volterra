# A weighted deficit at every boundary equilibrium

Fix a realization with \(M=-A\) a P-matrix, compact absorbing set, and a positive equilibrium \(z\). Choose a real vector \(u\), set \(p^\top=u^\top M^{-1}\), and write \(f(x)=r-Mx\). The identity \(p^\top f(x)=u^\top(z-x)\) follows from \(r=Mz\). If \(p>0\) and every feasible proper boundary equilibrium \(y\) has \(u^\top(z-y)>0\), the product \(\prod_j x_j^{p_j}\) proves permanence. Every boundary ergodic probability has mean density equal to its resident equilibrium and hence strictly positive mean weighted growth. The finite number of supports gives a common positive lower bound on those means. [Average-growth proof](POSITIVE.md)

## Computing the deficits

Put \(D_S=\det M_{SS}>0\), with \(D_\varnothing=1\). For \(j\notin S\) write \(J=S\cup\{j\}\). Let \(v_{S,j}\) be column \(j\) of \(\operatorname{adj} M_{JJ}\), extended by zeros outside \(J\). Then
\[
D_S\,u^\top(z-y^S)=\sum_{j\notin S}(u^\top v_{S,j})z_j .
\]
Indeed the \(j\)-coordinate of \(v_{S,j}\) is \(D_S\). Its resident coordinates are \(-D_S M_{SS}^{-1}M_{Sj}\), by expansion of the cofactors along the replaced column. Subtracting the resident equations gives the identity.

The certificate selects two or three coordinates on which \(u\) is strictly positive and sets the others to zero. For each of the 63 proper supports it requires a positive dot product with every projected column that is a nonzero polynomial. It checks that each support has at least one such column. It also requires a positive dot product with each projected column of the full adjugate, giving \(p>0\) after division by \(\det M\). The coordinates and their inequalities apply to every realization. The numerical values of the weights may depend on the interaction magnitudes.

A related sufficient condition from linear complementarity theory is the existence of an \(n\)-step vector for \(M^\top\). By definition this is a positive \(u\) with \(u_J^\top M_{JJ}^{-1}>0\) for every nonempty \(J\), which gives the required face inequalities directly. Here some coordinates of \(u\) may vanish and only one strict contribution is needed per face. [Chu, Definition 4](https://doi.org/10.1007/s10107-005-0671-7)

## Checking all magnitudes

The verifier uses a positive row and coordinate scaling to give the diagonal and a spanning tree unit magnitude. For \(M'=LMD\) with positive diagonal \(L,D\), the invasion rates are multiplied by \(L\) and the density coordinates by \(D^{-1}\). A common positive growth weight transfers by positive diagonal scaling. All other magnitudes are independent positive real variables. Each required dot product has coefficients that are exact polynomials in those variables.

For two positive unknown weights, let \(t\) denote the second divided by the first. A row \((x,y)\) with \(y>0\) gives a lower bound \(t>-x/y\). A row \((s,h)\) with \(s>0\) and \(h<0\) gives an upper bound \(t<s/(-h)\). If both bounds constrain positive \(t\), the lower lies below the upper when \(ys-xh>0\). The verifier proves this either by expanding that polynomial or by replacing \(x,h\) with the sums of their negative monomials and checking the resulting lower bound. Finitely many strictly compatible bounds give an admissible positive ratio for each realization.

With three weights the verifier first eliminates one. Write lower-bound rows as \(L+b t>0\) with \(b>0\), and upper-bound rows as \(U-a t>0\) with \(a>0\). Their remaining requirements are \(U>0\) and \(aL+bU>0\) for every such pair. Rows independent of \(t\) are retained. A coefficient of indeterminate sign can be replaced by its negative-monomial part, which makes the required inequality stronger because \(t>0\). Every accepted strict polynomial inequality has nonnegative coefficients and at least one strictly positive coefficient. Signs of gain monomials follow from the prescribed exact sign pattern. Run the verifier from this folder with `python check_coordinate_deficits.py`. [Exact verifier](check_coordinate_deficits.py) · [Coordinates for each pattern](coordinate-deficit-proofs.tsv)
