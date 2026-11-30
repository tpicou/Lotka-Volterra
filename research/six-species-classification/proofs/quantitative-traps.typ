= Quantitative estimates for boundary counterexamples <quantitative-traps>

== Three fast resident species <trap-three>

We give the fixed-time-scale realization of $T_1$ and $T_2$. Let $s=1$ or $-1$ select the pattern, with $a=(1,1,-1)$ and off-diagonal spoke coefficients $4 s a_i$ and $-7 s a_i$ in the order used above. Before scaling, take
$ r=(2-400s,2-400s,2+400s,-200,400,-200). $
Multiply both coefficients and growth rate in the last three equations by $10^6,10^9,10^11$, respectively. In the coordinates $u_0,u_1,u_2,w_0,w_1,w_2$ define
$ E_0 &= w_0-100-s(-u_0-9u_1+3u_2)/4, \
  E_1 &= w_1-(400-7s u_1-3w_0), \
  E_2 &= w_2-(-200+7s u_2+3w_1). $
At $E=0$ the slow rates are $f_i=2-2u_i-9u_(i+1)+3u_(i+2)$, with subscripts modulo three. Setting all $u_i=1/4$ gives the positive equilibrium. Each fast density there exceeds 90. At general $E$ the corrections $d_i$ to the three slow rates are $4s E_0$, $4s(E_1-3E_0)$ and $-4s(E_2+3E_1-9E_0)$.

Set $S=sum u_i$, $P=sum_(i<j) u_i u_j$, $H=(u_0 u_1 u_2)/S^3$ and $D=sum_i (u_i-u_(i+1))^2$. We claim the region $1/2<=S<=2$, $H<=1/54$, $abs(E_i)<=eta=10^(-6)$ traps positive trajectories. In this region $abs(d_i)<=52eta<1/4800$. Directly differentiating gives
$ S' &=2S-2S^2-2P+sum_i u_i d_i, \
 (log H)' &=-D/S+sum_i d_i-3(sum_i u_i d_i)/S. $
Since $0<=P<=S^2/3$, the first derivative is strictly inward at both mass bounds. Some $u_i<=3S/10$, since otherwise $H>(3/10)^3$. For this index $S/10<=S-3u_i$ and $(S-3u_i)^2<=2D$. Hence $D>=S^2/200$ and $(log H)'<=-1/800$.

The values of the three fast coordinates at $E=0$ are $100+s L_i(u)/4$, where the coefficients of each linear form have absolute sum 13. The error bounds now put all $w_i$ between 80 and 120 and give $abs(u_i')<=62$. Substitution in the fast equations yields
$ w'_0 &=10^6 w_0(-28E_0+9E_1+3E_2), \
  w'_1 &=-10^9 w_1 E_1, quad w'_2=-10^11 w_2 E_2. $
In particular $abs(w'_0)<=4800$ and $abs(w'_1)<=120000$. On either wall of the first error interval the inward contribution from $w'_0$ is at least $10^6 dot 80(28-9-3)eta=1280$, while the other terms of $E'_0$ have magnitude at most $13 dot 62/4$. On the second interval the corresponding bounds are $80000$ and $7 dot 62+3 dot 4800$. On the third they are $8000000$ and $7 dot 62+3 dot 120000$. All six inequalities are strict.

Start with $u=(1/10,1/10,4/5)$ and $E=0$. Here $S=1$, $H=1/125$. A first exit would require an outward or tangent derivative on a wall, contrary to the preceding strict bounds. Positivity on finite intervals follows by integration of each per-capita equation. Boundedness gives global continuation. Thus $min_i u_i<=S H^(1/3)<=2 H(0)^(1/3) exp(-t/2400)$. The same estimates apply to a relatively open set of positive initial states. This supplies an explicit counterexample for each choice of $s$.

== A return section when duplicate populations lose synchrony <clone-return>

Use the five population coordinates and the auxiliary log ratio $w$ of the signed extension theorem. At a node write $e$ for the expanding population, $z$ for the other absent populations and $v$ for the deviations of the residents. Include $w$ relative to its continued equilibrium in $v$ at a node where the duplicate is present. At a node where it is absent the resident population linearization is independent of $w$ along the equilibrium line. A quadratic Lyapunov norm for the Hurwitz resident block, continuity of the absent rates and a smaller neighbourhood give uniform constants $a,b,C>0$ with
$ a<=(log e)'<=C, quad z'_j<=-b z_j, quad
 D^+ norm(v)<=-b norm(v)+C(e+sum_j z_j). $
The nonlinear resident remainder is absorbed into $-b norm(v)$ after shrinking the neighbourhood. Take the exit at $e=rho$. Until exit,
$ integral e <=rho/a, quad integral z_j<=z_j(0)/b, quad
 b integral norm(v)<=norm(v(0))+C integral (e+sum z_j). $
The same differential inequality controls $sup norm(v)$ by $norm(v(0))+C(rho+sum z_j(0))/b$. Here and below the integrals run over the local passage.

At a line the two matched rates agree exactly at the equilibrium populations. The restoring term $-d u(exp(w)-1)$ points towards zero, and the other terms of the difference give
$ D^+ abs(w)<=C epsilon (norm(v)+e+sum z_j) $
on a fixed bounded interval of $w$, by affinity of the rates and smallness of the tuned coefficient changes. The three integral estimates bound outward drift by a constant times $epsilon$ independently of residence time. Small entry data and small $rho$ therefore preclude exit through any other wall. Interior points reach $e=rho$ in finite time.

In a sequence of passages of increasing duration, $z$ tends to zero at exit. At a hyperbolic node shift the solutions to their exit times and pass to a limit on compact backward intervals. The limit has $z=0$ and $e(t)<=rho exp(a t)$ for $t<=0$. Integration of the stable resident inequality from the remote past gives $norm(v(t))<=C' rho exp(a t)$, so the limit belongs to the one-dimensional unstable manifold. It crosses the section at a unique point since $e$ increases strictly. At an absent line, as coefficients approach the symmetric seed and entry values of $w$ tend to zero, the uniform drift bound gives $w->0$ throughout each long passage. The same backward-limit argument in the invariant plane then identifies the limiting exit.

Choose a small closed neighbourhood $B$ on the outgoing section of a clone-present node, centred on the symmetric branch point, in the topology of the nonnegative section. The exact flight reaches the next entrance in finite time with its next expander zero. For starts approaching this branch point and coefficients approaching the seed, finite-time continuity puts the next expander arbitrarily near zero at entry. Its residence time diverges by the upper bound on $(log e)'$. The preceding exit limit identifies the next branch point, also controlling the auxiliary coordinate at every absent line. Induction over five passages gives a common neighbourhood and sufficiently small tuned perturbations for which all positive starts in $B$ complete a circuit. Otherwise a sequence shrinking to the seed and the initial branch point would contradict this induction. Shrink the perturbation further so the continued hyperbolic branch hits the relative interior of $B$.

Fix these coefficients. In the five population coordinates the vector
$ q=(1,109/20000000,37/12500,47/50000000,151/100000) $
from the M4 witness gives $(log V)'<=-delta<0$, $V=product_i x_i^(q_i)$, throughout the five local neighbourhoods. At an absent line the population rates are independent of $w$ on the line. Strictness is therefore uniform there as well. The bounded flights contribute a common upper bound to the total increase of $log V$. Along any sequence of interior starts in $B$ with $V->0$, a subsequence has a population tending to zero. This population is an expander at one of the nodes and reaches a fixed positive exit height. Its bounded per-capita rate forces a passage time to diverge. The next expander is a contracting absent species on that passage. It tends to zero at exit and stays small during the bounded flight, so the next residence time diverges. Propagate to the last clone-present passage. Its exit converges to the continued branch point inside $B$. The integrated strict decrease on the long passages dominates every flight contribution. Compactness by contradiction gives a single $v_0>0$ for which every interior start in $B$ with $V<v_0$ returns to $B$ with $V_"return"<=V/exp(1)$. Such starts exist arbitrarily near the branch. Iteration gives return values tending to zero, at times tending to infinity because the logarithmic derivative is bounded. The inverse change of variables $t=u exp(w)$ gives a positive six-species trajectory violating permanence.
