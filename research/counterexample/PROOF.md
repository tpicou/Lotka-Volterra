# A six-species counterexample without any of the four five-species motifs

## Statement and dependencies

The [paper draft](paper.pdf) presents the written proof below. The [Lean verification](LEAN.md) gives a second route through the dynamical argument, including the attraction of the four connections on the boundary and in the full orthant.

Consider the Lotka–Volterra equations

$$
\dot x_i=x_i f_i(x),\qquad f(x)=r+Ax,
$$

on $X=\mathbb R_{\geq0}^6$, with

$$
A=\begin{pmatrix}
-1&1&2&0&0&0\\
-2&-2&0&12&0&0\\
-1&0&-1&0&0&0\\
0&0&0&-1&-24&0\\
0&0&0&0&-1&1\\
0&12&0&0&0&-1
\end{pmatrix},\qquad
r=(1,3,3,1,-3,1)^\top.
$$

**Theorem.** This matrix has negative diagonal, satisfies (C1) and (C2), and contains none of the four motifs $M_1,\ldots,M_4$ in Beldiman and Halanay. Nevertheless, the system has a strictly positive equilibrium and an asymptotically stable heteroclinic cycle on the boundary. There is an open neighborhood of the cycle containing strictly positive initial states, and the minimum of the six densities tends to zero for every start in that neighborhood. This realization disproves qualitative permanence for its sign pattern. The complete [six-species classification](../six-species-classification/) identifies it as the relay obstruction obtained by routing the positive edge of motif $M_1$ from species 2 through 6 to 5.

Here (C1) says that each simple cycle product of length at least two is nonpositive, and (C2) says that every negative cycle product has exactly one negative factor. Motif containment means an injection of vertices preserving each nonzero signed entry; motif zeros permit additional interactions.

We prove convergence on every connecting face below. For attraction within the boundary we use Beldiman and Halanay's Proposition 2.3. For attraction from the interior we use Hofbauer's Theorem 1(b), also stated as Theorem 2.2 in their paper. The Python checker verifies the arithmetic hypotheses of the argument. [Beldiman and Halanay, §2](https://arxiv.org/html/2610.38374v3#S2) · [Hofbauer (1994)](https://homepage.univie.ac.at/josef.hofbauer/94tatra1.pdf) · [Prior-work review](NOVELTY.md)

## 1. Signs, motifs, and the interior equilibrium

An entry $a_{ij}$ is the effect of species $j$ on species $i$. The nonzero simple cycle products are exactly

$$
a_{12}a_{21}=-2,\qquad a_{13}a_{31}=-2,\qquad
a_{24}a_{45}a_{56}a_{62}=-3456.
$$

All have exactly one negative factor. All other cycle products vanish. This proves (C1) and (C2). In particular, there is no directed triangle. Each $M_k$ has a nonzero directed triangle, as can be read from the four arrays in [the source paper, §6](https://arxiv.org/html/2610.38374v3#S6). Consequently none can embed, even with additional edges allowed at its zero entries. The checker independently tests all $4\cdot6!/1!=2880$ injections.

Direct substitution gives

$$
x^*=\frac1{10376}(24797,1759,6331,1832,356,31484)^\top>0,
\qquad r+Ax^*=0.
$$

The construction replaces the original positive interaction $2\to5$ by $2\to6\to5$. At every equilibrium where species 6 is present, $x_6=1+12x_2$, so $f_5=-3+x_6-x_5=-2+12x_2-x_5$. This identity concerns equilibria; convergence of trajectories is proved below without treating the relay as instantaneous.

## 2. Four boundary equilibria

Write $X_I=\{x\in X:x_j=0\text{ for }j\notin I\}$. The proposed cycle is

$$
E_{136}\longrightarrow E_{1346}\longrightarrow E_{1246}
\longrightarrow E_{1256}\longrightarrow E_{136},
$$

where

$$
\begin{aligned}
E_{136}&=(7/3,0,2/3,0,0,1),\\
E_{1346}&=(7/3,0,2/3,1,0,1),\\
E_{1246}&=(17/4,13/4,0,1,0,40),\\
E_{1256}&=(5/4,1/4,0,0,1,4).
\end{aligned}
$$

For an absent species $j$, its invasion rate is $\lambda_j(E)=f_j(E)$. Every resident rate is zero. The complete absent-species table is

| Equilibrium | Absent-species invasion rates | Unique invader |
|---|---|---|
| $E_{136}$ | $\lambda_2=-5/3$, $\lambda_4=1$, $\lambda_5=-2$ | 4 |
| $E_{1346}$ | $\lambda_2=31/3$, $\lambda_5=-2$ | 2 |
| $E_{1246}$ | $\lambda_3=-5/4$, $\lambda_5=37$ | 5 |
| $E_{1256}$ | $\lambda_3=7/4$, $\lambda_4=-23$ | 3 |

The resident Jacobians are Hurwitz, as follows from the diagonal certificates in the next section: each resident block is a principal submatrix of one of the certified face blocks. More explicitly, if $D A_{II}+A_{II}^\top D<0$, then the resident Jacobian $J=\operatorname{diag}(E_I)A_{II}$ has Lyapunov weight $D\operatorname{diag}(E_I)^{-1}$. Thus all four equilibria are internally stable and hyperbolic, with exactly one unstable eigenvalue.

## 3. Three connecting faces and diagonal certificates

For a face block $B=A_{KK}$, let $H=-(DB+B^\top D)$. In each display the entries of $D$ follow the increasing order of $K$.

* For $K_1=\{1,3,4,6\}$, take $D_1=\operatorname{diag}(1,2,1,1)$. Then $H_1=\operatorname{diag}(2,4,2,2)>0$.
* For $K_2=\{1,2,3,4,6\}$, take $D_2=\operatorname{diag}(1,1/2,2,36,1/144)$. Species 1 and 3 give positive scalar blocks 2 and 4. The remaining block, in order $(2,4,6)$, is

$$
\begin{pmatrix}2&-6&-1/12\\-6&72&0\\-1/12&0&1/72\end{pmatrix}.
$$

Its Schur complement after eliminating species 4 and 6 is $2-36/72-(1/144)/(1/72)=1>0$.

* For $K_3=\{1,2,3,5,6\}$, take $D_3=\operatorname{diag}(1,1/2,2,1/144,1/144)$. Again the scalar blocks for 1 and 3 are 2 and 4. In order $(2,5,6)$ the remaining block is

$$
\begin{pmatrix}2&0&-1/12\\0&1/72&-1/144\\-1/12&-1/144&1/72\end{pmatrix}.
$$

Eliminating species 5 leaves the positive species-6 pivot $1/96$; eliminating it leaves the positive species-2 pivot $4/3$. Hence $H_3>0$.

The principal restriction of $D_3$ to $J=\{1,2,5,6\}$ will also be used below.

For completeness, the convergence consequence follows directly from a Volterra Lyapunov function. If $\widehat x$ is a saturated equilibrium in $X_K$, use

$$
V(x)=\sum_{i\in K}d_i(x_i-\widehat x_i\log x_i),
$$

with the logarithmic term omitted when $\widehat x_i=0$. Then

$$
\dot V=\sum_{i\in K\setminus\operatorname{supp}\widehat x}
d_i x_i\lambda_i(\widehat x)
-\tfrac12(x-\widehat x)_K^\top H(x-\widehat x)_K
\leq-c\|x-\widehat x\|^2.
$$

For positive coordinates in $K$, its sublevel sets bound every coordinate above and bound the target-resident coordinates away from zero. Thus solutions are global and bounded, the squared distance has finite integral and bounded derivative, and $x(t)\to\widehat x$.

Apply this to the following three connections:

| Connecting face | Target | Saturation check |
|---|---|---|
| $X_{K_1}$ | $E_{1346}$ | Full support in the face |
| $X_{K_2}$ | $E_{1246}$ | $\lambda_3=-5/4<0$ |
| $X_{K_3}$ | $E_{136}$ | $\lambda_2=-5/3<0$, $\lambda_5=-2<0$ |

Every relative-interior orbit of the respective face converges to its stated target.

## 4. The fourth connection: an exact logarithmic identity

It remains to prove convergence to $E_{1256}$ inside $X_K$ for $K=\{1,2,4,5,6\}$. Here $x_3=0$. All statements in this section concern initial values positive in every coordinate of $K$.

First establish global boundedness by scalar logistic comparisons. Bound $x_4$ above using $f_4\leq1-x_4$, then successively bound $x_2$, $x_6$, $x_5$ and $x_1$ using

$$
\begin{aligned}
f_2&\leq3+12B_4-2x_2,& f_6&\leq1+12B_2-x_6,\\
f_5&\leq B_6-x_5,& f_1&\leq1+B_2-x_1,
\end{aligned}
$$

where each $B_i$ is the already obtained upper bound. Also $f_1\geq1-x_1$, so $x_1(t)\geq\min\{x_1(0),1\}>0$.

Define, only along these positive solutions,

$$
H(x)=\frac{x_1^{144}x_4}{x_2^{72}x_5^{24}x_6^{24}}.
$$

The exact cancellation

$$
\frac{d}{dt}\log H
=144f_1-72f_2+f_4-24f_5-24f_6
=-23-865x_4
$$

implies $H(x(t))\leq H(x(0))e^{-23t}$. Using the upper bounds on $x_2,x_5,x_6$ and the positive lower bound on $x_1$ gives

$$
0<x_4(t)\leq C e^{-23t}
$$

for a constant depending on the initial value. In particular $x_4$ is integrable.

Now put $y=(x_1,x_2,x_5,x_6)$ and $y^*=(5/4,1/4,1,4)$. On $J=\{1,2,5,6\}$, use the positive diagonal $D=\operatorname{diag}(1,1/2,1/144,1/144)$ from §3 and the nonnegative relative-entropy function

$$
W(y)=\sum_{i\in J}d_i\left(y_i-y_i^*-y_i^*\log\frac{y_i}{y_i^*}\right).
$$

The only forcing from species 4 into this subsystem is $12x_4$ in $f_2$. Hence, for some $c>0$,

$$
\dot W\leq-c\|y-y^*\|^2+12d_2(x_2-1/4)x_4
\leq-c\|y-y^*\|^2+C' x_4.
$$

Integrating and using $W\geq0$ shows that $\int_0^\infty\|y(t)-y^*\|^2dt<\infty$. The already established bounds make the derivatives of $y$ bounded, so the squared distance is uniformly continuous. A nonnegative uniformly continuous function with finite integral tends to zero: otherwise intervals of a fixed minimum width around infinitely many positive peaks would force an infinite integral. Therefore $y(t)\to y^*$.

Together with $x_4(t)\to0$, this proves that every relative-interior orbit of $X_K$ converges to $E_{1256}$. This proof uses no inference from a simulated trajectory or from an invasion graph.

## 5. Existence of the four connections

At each source equilibrium in §2, its resident eigenvalues and all but one invasion eigenvalue have negative real parts. Its one-dimensional unstable manifold has a branch where the unique invading species is positive. This branch lies in the relative interior of the union of the source and target supports: coordinate faces are invariant, and the source-resident coordinates remain positive.

The four union faces are exactly $K_1$, $K_2$, $K$ and $K_3$. The convergence arguments in §§3–4 therefore carry each branch to the next equilibrium. They give actual heteroclinic connections, completing the displayed boundary cycle $\Gamma$.

## 6. Attraction and failure of qualitative permanence

Species 1 and 6 are present at every cycle equilibrium, so their characteristic-matrix columns vanish and may be deleted. Order the remaining columns by the invaders $(4,2,5,3)$ and the rows in cycle order. The matrix is

$$
C=\begin{pmatrix}
1&-5/3&-2&0\\
0&31/3&-2&0\\
0&0&37&-5/4\\
-23&0&0&7/4
\end{pmatrix}.
$$

Every row and every remaining column has exactly one positive entry. Thus $\Gamma$ is simple, and §2 gives hyperbolicity and internal stability. Proposition 2.3 gives asymptotic stability within $\partial X$. In the facet argument for that proposition, the facets $x_1=0$ and $x_6=0$ are disjoint from the compact cycle, since both species stay positive on every connection and at its endpoints. In each other facet, deleting its uniquely invading species breaks the cycle into paths.

Take

$$
q=(200,17,88,2620)^\top>0.
$$

Exact multiplication gives

$$
Cq=(-13/3,-1/3,-19,-15)^\top<0.
$$

Consequently $p=-q<0$ satisfies $Cp>0$, componentwise. In the full six-column matrix one may assign weight $-1$ to each of the two deleted zero columns. Hofbauer's theorem gives asymptotic stability of $\Gamma$ in $X$.

Its basin contains a relative neighborhood of $\Gamma$, hence strictly positive points. For an interior solution attracted to it, $\min_i x_i(t)\to0$, because every point of $\Gamma$ has at least one zero coordinate. Such a solution cannot have all its coordinates eventually bounded below by a positive constant. The system is not permanent. Since it also has $x^*>0$, its sign pattern is not qualitatively permanent. Combined with §1, this disproves four-motif containment in dimension six. $\square$

## 7. Independent invasion-graph cross-check

The exact checker supplies a second certificate for the difficult face $K=\{1,2,4,5,6\}$, suitable for the source paper's Lemma 3.2. This certificate is supplementary; §4 gives direct convergence.

If species 6 is absent, then $f_5=-3-x_5$, so no feasible equilibrium contains species 5. There are exactly eight feasible supports, all subsets of $\{1,2,4\}$. If species 6 is present, eliminating $x_6=1+12x_2$ yields exactly ten feasible supports:

$$
6,\ 16,\ 26,\ 46,\ 126,\ 146,\ 246,\ 256,\ 1246,\ 1256.
$$

At each of these 18 equilibria, every species in $K$ absent from the support has a nonzero invasion rate. The full equilibrium on $K$ is infeasible because its species-4 coordinate is $-23/865$.

The graph has an elementary acyclicity proof. Species 6 can never be lost along an invasion edge, because its rate when absent is $1+12x_2>0$. Thus a directed cycle would stay in one of the two layers determined by presence of species 6.

In either layer, species 1 cannot be lost: its absent rate is $1+x_2>0$. Species 2 cannot be lost either: if absent at a target equilibrium, then $x_1\leq1$, so its rate is at least $3-2=1$. In the lower layer species 5 is absent throughout. In the upper layer, every support containing 5 contains 2. If 5 were lost while 2 remained, the target's $x_2$ would be one of $1/4,3/2,13/4,15/2$, giving $\lambda_5=-2+12x_2\geq1>0$, a contradiction.

Along a supposed cycle, only species 4 could therefore change membership. Opposite edges between a fixed support $P$ and $P\cup\{4\}$ would require the same rate $\lambda_4(E_P)$ to have both signs. This is impossible. The graph is acyclic. The target is strictly saturated in $K$ because $\lambda_4(E_{1256})=-23$, and its resident face has the explicit diagonal certificate from §3.

The checker reconstructs all supports and rates from the integer inputs, rather than relying on this support list. It reports 18 feasible proper supports, 72 directed edges, and a topological ordering. It also verifies the logarithmic cancellation, diagonal certificates, equilibrium residuals, cycle conditions, motif exclusion, and the four attraction margins.
