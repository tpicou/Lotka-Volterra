# An explicit trapping region for the two nine-interaction systems

The two six-species examples have the same three-dimensional reduction. The argument here gives numerical coefficients and a positive trajectory approaching the extinction boundary in each example. Let \(e\in\{-1,1\}\) and order the coordinates as \(u_0,u_1,u_2,w_0,w_1,w_2\). Begin with diagonal entries \(-1\), \(A_{u_iw_i}=4e a_i,\ A_{w_i u_i}=-7e a_i\), \(a=(1,1,-1)\), and \(A_{w_1w_0}=-3,\ A_{w_2w_1}=3,\ A_{w_0w_2}=3\). All other off-diagonal entries vanish. Use the growth vector
\[
 (2-400e,\,2-400e,\,2+400e,\,-200,\,400,\,-200).
\]
Multiply the last three rows of **both** \(A\) and \(r\) by \(10^6,10^9,10^{11}\), respectively. These are the coefficients of the actual systems below. The unscaled Schur reduction has slow per-capita rates
\[
 f_i(u)=2-2u_i-9u_{i+1}+3u_{i+2}
\]
with indices modulo three. Its positive equilibrium is \((1/4,1/4,1/4)\). At the unit \(i\)-axis equilibrium the invasion rate of \(i+1\) is \(5\) and that of \(i+2\) is \(-7\). The full positive equilibrium is obtained by setting all three errors below to zero at the reduced equilibrium. Its three fast coordinates exceed 90. Row scaling preserves these equilibrium statements. [Lean verification of both reductions, their real graph and equilibrium data](../../Maths/SixSpeciesClassification/SchurCycle.lean)

## The slow coordinates

Put \(S=u_0+u_1+u_2,\ P=u_0u_1+u_1u_2+u_2u_0,\ H=u_0u_1u_2/S^3\), and \(D=\sum_i(u_i-u_{i+1})^2\). For \(\dot u_i=u_i(f_i+d_i)\), direct differentiation on positive coordinates gives
\[
 S'=2S-2S^2-2P+\sum_i u_id_i,\qquad
 (\log H)'=-D/S+\sum_i d_i-3\sum_i u_i d_i/S .
\]
Assume \(1/2\le S\le2,\ H\le1/54\), and \(u_i\ge0\). Some \(u_i\le3S/10\), since otherwise \(H>(3/10)^3>1/54\). For this \(i\), \(S-3u_i\ge S/10\). Its square is at most \(2[(u_{i+1}-u_i)^2+(u_{i+2}-u_i)^2]\), so \(D\ge S^2/200\). If \(|d_i|\le1/4800\), the correction to the logarithmic derivative is at most \(6/4800\). Thus
\[
 (\log H)'\le-1/800.
\]
At \(S=1/2\) the mass derivative is positive by \(P\le S^2/3\). At \(S=2\) it is negative by \(P\ge0\). These estimates are strict on the corresponding surfaces. [Lean verification of the differential identity and uniform contraction](../../Maths/SixSpeciesClassification/SchurTrap.lean)

## The fast coordinates

Define three deviations in the order in which scalar Schur pivots are restored:
\[
 \begin{aligned}
 E_0&=w_0-100-e(-u_0-9u_1+3u_2)/4,\\
 E_1&=w_1-(400-7e u_1-3w_0),\\
 E_2&=w_2-(-200+7e u_2+3w_1).
 \end{aligned}
\]
Impose \(|E_i|\le d=10^{-6}\), in addition to the slow bounds above. The fast densities differ from the three exact critical graph values by \(E_0,\ E_1-3E_0,\ E_2+3E_1-9E_0\), respectively. The slow per-capita errors are these three differences multiplied by \(4e,4e,-4e\), respectively. Thus each \(|d_i|\le52d<1/4800\). The graph values have the form \(100+e L_i(u)/4\), where each \(L_i\) has coefficient absolute sum \(13\). Since \(0\le u_i\le2\), all three fast densities lie between 80 and 120. Each \(|\dot u_i|\le62\), using the absolute coefficient bound on \(f_i\).

Direct substitution in the actual six equations gives
\[
 \dot w_0=10^6w_0(-28E_0+9E_1+3E_2),\qquad
 \dot w_1=-10^9w_1 E_1,\qquad
 \dot w_2=-10^{11}w_2 E_2.
\]
The first implies \(|\dot w_0|\le4800\); the second gives \(|\dot w_1|\le120000\).

* At \(E_0=\pm d\), the signed inward contribution from \(\dot w_0\) is at least \(10^6\cdot80(28-9-3)d=1280\). The derivative of the subtracted slow-coordinate expression has magnitude at most \(13\cdot62/4<202\).
* At \(E_1=\pm d\), the inward contribution from \(\dot w_1\) is at least \(10^9\cdot80d=80000\). The magnitude of \(7e\dot u_1+3\dot w_0\) is at most \(7\cdot62+3\cdot4800<80000\).
* At \(E_2=\pm d\), the inward contribution from \(\dot w_2\) is at least \(10^{11}\cdot80d=8000000\). The magnitude of \(-7e\dot u_2-3\dot w_1\) is at most \(7\cdot62+3\cdot120000<8000000\).

Take \(u(0)=(1/10,1/10,4/5)\) and choose \(w(0)\) by \(E_i(0)=0\). All coordinates are positive. Initially \(S=1,\ H=1/125\), so all inequalities are strict. The polynomial vector field has a unique local solution. Positivity is preserved on every finite interval by integrating the per-capita rate. A first contact with any upper constraint would have nonnegative derivative there, and a first contact with a lower constraint would have nonpositive derivative. The strict inwards estimates contradict these signs. For the \(H\)-constraint the logarithmic derivative applies because the coordinates stay positive. The trajectory therefore stays in the bounded region. Finite-dimensional ODE continuation gives global forward existence. Integration yields \(H(t)\le H(0)e^{-t/800}\); the smallest of the slow coordinates is at most \(S H(t)^{1/3}\le2H(t)^{1/3}\). Thus the trajectory approaches the extinction boundary. The argument applies to the open set of positive initial conditions satisfying the same strict inequalities, and proves failure of qualitative permanence for each sign pattern using explicit coefficients.

## Formal verification

Lean verifies the original six equations, the existence of a strictly positive compatible equilibrium, global forward existence of a positive trajectory from the stated initial data, the invariant bounds and its approach to the boundary. In its existence proof, Lean first caps the inputs to per-capita rates at 200 in log-density coordinates. This gives a bounded Lipschitz vector field with a global solution. The first-contact proof shows that along the entire forward trajectory every density is at most 120, so the cap is inactive and this trajectory solves the original system. The final conjunction applies the repository's original definition of qualitative permanence to the two specified sign matrices. It has no hypotheses. Its kernel axiom report contains just `propext`, `Classical.choice` and `Quot.sound`. [Full theorem and trajectory](../../Maths/SixSpeciesClassification/SchurNonpermanence.lean) · [Exact vector field and fast walls](../../Maths/SixSpeciesClassification/SchurTube.lean) · [Global existence and first contact](../../Maths/SixSpeciesClassification/SchurFlowTools.lean)
