= Exact saddle and connecting-face certificates <app-faces>

We give the rational data for the two five-saddle obstructions and the two
four-saddle reduced systems. The arithmetic alone is not a connection theorem.
The following argument explains how each table supplies the hypotheses needed
for a connecting orbit and attraction.

Write $E_S$ for the equilibrium supported on $S$, with resident coordinates
$x_S=-A_(S S)^(-1)r_S$ and missing-species rates
$lambda_i(S)=r_i+A_(i S)x_S$. Resident coordinates in each row below are listed
in increasing species order. The minimum $H_S$ is over all leading Hurwitz
determinants of $det(s I-"diag"(x_S)A_(S S))$; its strict positivity certifies
internal asymptotic stability. The vector $q$ is indexed by the invaders in
the stated cycle order. The contraction margin in the table is
$m_S=-sum_j q_j lambda_(j)(S)$ in that invader order.

For each matrix, the displayed minimum principal minor of each order is
positive. Hence $-A$ is a P-matrix, and every principal subsystem has compact
absorption [1, Lemma 6.3]. This includes the reduced $F_2$ matrix even though
it has a mutualistic pair. All equilibrium formulas therefore have nonzero
denominators. Feasible nodes, strictly positive unique invaders, negative
remaining missing rates, and the positive Hurwitz determinants make the nodes
hyperbolic saddles with one-dimensional unstable manifolds. The inward branch
at $E_S$ lies in the relative interior of $K=S union T$ for the next node $T$.

There are two tests for its forward endpoint. A full-face diagonal Lyapunov
function, together with strict saturation of $T$ in $K$, gives convergence to
$E_T$ by [2, Lemma 3.1]. In the other test the full face $K$ has no positive
equilibrium. We list every feasible proper support in $K$ in a topological
order of the invasion graph. All missing rates in this face are nonzero.
An edge $U arrow.r V$ requires positive growth at $U$ for each gained species
and negative growth at $V$ for each lost species. Every such edge points
forward in the displayed order.

For clarity the acyclic-face argument uses compact absorption, the P-property,
and the resident equations, rather than a sign assertion about a reduced
matrix. Every invariant resident probability measure has mean
$-A_(S S)^(-1)r_S$, by integrating the resident logarithmic equations.
Induction over proper faces and the stated acyclic order give their boundary
Morse decomposition, as in @boundary-face-induction. Since the algebraic
equilibrium on $K$ has a nonpositive coordinate, the corresponding coordinate
of $A_(K K)^(-1)log x_K$ has derivative $x_i-v_i>=x_i$; compact interior return
sets are therefore impossible. A boundary omega-limit component reached from
the relative interior must be saturated: a strictly positive missing mean
rate would contradict boundedness of the corresponding population. The
P-matrix complementarity property makes the saturated equilibrium unique.
It is $E_T$, whose resident block has the Lyapunov certificate below. Thus the
inward branch converges to $E_T$. This is the connection argument of
[2, Lemma 3.2], with its compactness and principal-minor hypotheses explicitly
checked here.

Every cycle has exactly one positive characteristic entry in each changing
species column and in each row. Species resident throughout have zero columns
and are omitted. Simplicity, internal stability and the face connections give
boundary asymptotic stability [2, Proposition 2.3]. The strictly positive
$q$ and the margins $m_S>0$ then give asymptotic attraction in the full
orthant by the characteristic-matrix criterion [2,5]. The relative basin
contains strictly positive starts, so these cycles disprove permanence.
The face-sink continuation proof in the main text preserves the construction
after sufficiently small additional interactions of prescribed signs.

The exact checker recomputes every entry below from the displayed matrices.
It also checks all resident Hurwitz determinants, all principal minors,
the complete feasible-support lists, every invasion edge, and every supplied
Sylvester minor. No floating-point eigenvalues or numerical trajectories enter.


#pagebreak()
== N1

Use the six-species matrix

#block[
#set text(size: 9.7pt)
$A=mat(-1,0,0,16,32,0;0,-1,32,0,0,16;0,-16,-1,0,0,0;-32,0,0,-1,0,0;-16,0,0,0,-1,8;0,0,16,0,-64,-1)$
]

$r=(-1339,-1678,174,1693,455,797)^top$.

$z=frac(1,139466753)vec(7164264053,1267302146,3990380686,6860763133,2629313631,6725020733)$.

Direct substitution verifies $r+A z=0$. The minimum principal minors of $-A$, by increasing order, are $(1,1,1,513,263681,139466753)$.

The cycle is $1234 arrow.r 1246 arrow.r 1456 arrow.r 1356 arrow.r 1235 arrow.r 1234$. Its invaders are $(6,5,3,2,4)$, and $q=(13,100,4,1,5)^top$.

#block[
#set text(size: 9pt)
#table(
 columns: (0.65fr,3.8fr,1.55fr),
 align: left,
 inset: 4pt,
[*Support $S$*],
[*Resident coordinates $x_S$*],
[*Minimum $H_S$*],
[$1234$],
[$(frac(2861,57),frac(3890,513),frac(27022,513),frac(4949,57))$],
[$frac(33734,171)$],
[$1246$],
[$(frac(2861,57),11074,frac(4949,57),797)$],
[$frac(684457,57)$],
[$1456$],
[$(frac(13427829,263681),frac(16721405,263681),frac(3092319,263681),frac(12245341,263681))$],
[$frac(45486894,263681)$],
[$1356$],
[$(frac(244389,1025),174,frac(50527,1025),frac(436797,1025))$],
[$frac(910063,1025)$],
[$1235$],
[$(frac(1469,57),frac(3890,513),frac(27022,513),frac(2431,57))$],
[$frac(22004,171)$]
)
]

#block[
#set text(size: 9pt)
#table(
 columns: (0.5fr,1.8fr,1.8fr,1.4fr),
 align: left,
 inset: 4pt,
[*$S$*],
[*Unique expanding rate*],
[*Other missing rate*],
[*$m_S$*],
[$1234$],
[$lambda_6=frac(841213,513)$],
[$lambda_5=frac(-19841,57)$],
[$frac(6921131,513)$],
[$1246$],
[$lambda_5=frac(343591,57)$],
[$lambda_3=-177010$],
[$frac(5999180,57)$],
[$1456$],
[$lambda_3=174$],
[$lambda_2=frac(-246531262,263681)$],
[$frac(63009286,263681)$],
[$1356$],
[$lambda_2=frac(10976002,1025)$],
[$lambda_4=frac(-6085123,1025)$],
[$frac(19449613,1025)$],
[$1235$],
[$lambda_4=frac(49493,57)$],
[$lambda_6=frac(-559043,513)$],
[$frac(5040374,513)$]
)
]

All the displayed resident coordinates, Hurwitz minima and contraction margins are strictly positive.

The full-face test proves $1246 arrow.r 1456$ on $12456$, $1456 arrow.r 1356$ on $13456$, $1235 arrow.r 1234$ on $12345$. Each of these union faces has negative diagonal, nonpositive reciprocal products and no directed cycle of length at least three; the qualitative diagonal Lyapunov criterion applies [1, condition (1.2)].


For $1234 arrow.r 1246$, the union face is $12346$. Its graph has 18 vertices and 62 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,3,4,6,23,14,34,36,46,134,234,26,146,346,1234,246,1346,1246)$
]

The target block on $1246$ satisfies the same qualitative diagonal Lyapunov criterion.


For $1356 arrow.r 1235$, the union face is $12356$. Its graph has 13 vertices and 32 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,3,6,23,36,26,5,15,35,135,235,1356,1235)$
]

The target block on $1235$ satisfies the same qualitative diagonal Lyapunov criterion.


#pagebreak()
== N2

Use the six-species matrix

#block[
#set text(size: 9.7pt)
$A=mat(-1,0,0,0,0,4;0,-1,64,0,32,0;0,0,-1,8,2,0;0,0,-64,-1,0,32;0,-16,0,0,-1,0;-32,0,0,-32,0,-1)$
]

$r=(-77,-1749,-176,-275,728,1177)^top$.

$z=(23,43,8,13,40,25)^top$.

Direct substitution verifies $r+A z=0$. The minimum principal minors of $-A$, by increasing order, are $(1,1,1,129,67201,36835457)$.

The cycle is $1346 arrow.r 1356 arrow.r 1256 arrow.r 2456 arrow.r 2346 arrow.r 1346$. Its invaders are $(5,2,4,3,1)$, and $q=(16,10,13,132,1000)^top$.

#block[
#set text(size: 9pt)
#table(
 columns: (0.65fr,3.8fr,1.55fr),
 align: left,
 inset: 4pt,
[*Support $S$*],
[*Resident coordinates $x_S$*],
[*Minimum $H_S$*],
[$1346$],
[$(frac(890263,67201),frac(445368,67201),frac(1534093,67201),frac(1516185,67201))$],
[$frac(4385909,67201)$],
[$1356$],
[$(frac(4631,129),1280,728,frac(3641,129))$],
[$frac(267304,129)$],
[$1256$],
[$(frac(4631,129),frac(21547,513),frac(28712,513),frac(3641,129))$],
[$frac(1191883,7353)$],
[$2456$],
[$(frac(21547,513),frac(37389,1025),frac(28712,513),frac(9977,1025))$],
[$frac(25271411,175275)$],
[$2346$],
[$(frac(4909355,1537),frac(118712,1537),frac(48653,1537),frac(252153,1537))$],
[$frac(5328873,1537)$]
)
]

#block[
#set text(size: 9pt)
#table(
 columns: (0.5fr,1.8fr,1.8fr,1.4fr),
 align: left,
 inset: 4pt,
[*$S$*],
[*Unique expanding rate*],
[*Other missing rate*],
[*$m_S$*],
[$1346$],
[$lambda_5=728$],
[$lambda_2=frac(-89030997,67201)$],
[$frac(107552722,67201)$],
[$1356$],
[$lambda_2=103467$],
[$lambda_4=frac(-10486643,129)$],
[$frac(2853929,129)$],
[$1256$],
[$lambda_4=frac(81037,129)$],
[$lambda_3=frac(-32864,513)$],
[$frac(2130271,7353)$],
[$2456$],
[$lambda_3=frac(119758856,525825)$],
[$lambda_1=frac(-39017,1025)$],
[$frac(1402517336,175275)$],
[$2346$],
[$lambda_1=frac(890263,1537)$],
[$lambda_5=frac(-77430744,1537)$],
[$frac(348628904,1537)$]
)
]

All the displayed resident coordinates, Hurwitz minima and contraction margins are strictly positive.

The full-face test proves $1346 arrow.r 1356$ on $13456$, $1256 arrow.r 2456$ on $12456$, $2346 arrow.r 1346$ on $12346$. Each of these union faces has negative diagonal, nonpositive reciprocal products and no directed cycle of length at least three; the qualitative diagonal Lyapunov criterion applies [1, condition (1.2)].


For $1356 arrow.r 1256$, the union face is $12356$. Its graph has 12 vertices and 28 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,5,6,35,16,56,25,156,356,256,1356,1256)$
]

The target block on $1256$ satisfies the same qualitative diagonal Lyapunov criterion.


For $2456 arrow.r 2346$, the union face is $23456$. Its graph has 13 vertices and 31 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,5,6,35,46,56,25,346,456,356,256,2456,2346)$
]

The target block on $2346$ satisfies the same qualitative diagonal Lyapunov criterion.


#pagebreak()
== F1

The unscaled six-species matrix for the fast lift is

#block[
#set text(size: 9.7pt)
$A_0=mat(-1,0,0,0,0,2;0,-1,0,0,-64,0;0,0,-1,64,0,4;0,0,-64,-1,0,0;0,4,0,128,-1,0;-4,0,0,0,16,-1)$
]

Eliminating species 6 and then 5 by Schur complementation gives

#block[
#set text(size: 9.7pt)
$B=mat(-9,128,0,4096;0,-257,0,-8192;-16,256,-1,8256;0,0,-64,-1)$
]

$r=(frac(-51871,256),408,frac(-3251,8),1)^top$.

$z=(frac(234792545,2560166144),frac(11071064,10000649),frac(2462473,160010384),frac(150757,10000649))^top$.

Direct substitution verifies $r+B z=0$. The minimum principal minors of $-B$, by increasing order, are $(1,9,2313,10000649)$.

The cycle is $12 arrow.r 14 arrow.r 34 arrow.r 23 arrow.r 12$. Its invaders are $(4,3,2,1)$, and $q=(4,5,1,6)^top$.

#block[
#set text(size: 9pt)
#table(
 columns: (0.65fr,3.8fr,1.55fr),
 align: left,
 inset: 4pt,
[*Support $S$*],
[*Resident coordinates $x_S$*],
[*Minimum $H_S$*],
[$12$],
[$(frac(38497,592128),frac(408,257))$],
[$frac(26881633,65792)$],
[$14$],
[$(frac(110745,256),1)$],
[$frac(996961,256)$],
[$34$],
[$(frac(62797,4227080),frac(26009,528385))$],
[$frac(270869,4227080)$],
[$23$],
[$(frac(408,257),frac(77,2056))$],
[$frac(838925,2056)$]
)
]

#block[
#set text(size: 9pt)
#table(
 columns: (0.5fr,1.8fr,1.8fr,1.4fr),
 align: left,
 inset: 4pt,
[*$S$*],
[*Unique expanding rate*],
[*Other missing rate*],
[*$m_S$*],
[$12$],
[$lambda_4=1$],
[$lambda_3=frac(-37111,37008)$],
[$frac(37523,37008)$],
[$14$],
[$lambda_3=frac(14849,16)$],
[$lambda_2=-7784$],
[$frac(50299,16)$],
[$34$],
[$lambda_2=frac(2515352,528385)$],
[$lambda_1=frac(-135445151,135266560)$],
[$frac(84370397,67633280)$],
[$23$],
[$lambda_1=frac(38497,65792)$],
[$lambda_4=frac(-359,257)$],
[$frac(68317,32896)$]
)
]

All the displayed resident coordinates, Hurwitz minima and contraction margins are strictly positive.

The full-face test proves $12 arrow.r 14$ on $124$, $23 arrow.r 12$ on $123$. Each of these union faces has negative diagonal, nonpositive reciprocal products and no directed cycle of length at least three; the qualitative diagonal Lyapunov criterion applies [1, condition (1.2)].


For $14 arrow.r 34$, the union face is $134$. Its graph has 4 vertices and 4 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,4,14,34)$
]

The target block on $34$ satisfies the same qualitative diagonal Lyapunov criterion.


For $34 arrow.r 23$, the union face is $234$. Its graph has 5 vertices and 6 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,2,4,34,23)$
]

The target block on $23$ satisfies the same qualitative diagonal Lyapunov criterion.


This certifies the reduced four-saddle cycle. Reverse the two scalar eliminations using the fast-resident construction in the main text. Choose the constant offsets large enough that both critical-graph resident abundances are positive on a compact neighbourhood of this cycle and its positive equilibrium, then choose the row speeds successively large. The attracting slow manifold and the strict face-sink and contraction conditions preserve all four connections and attraction. This yields a six-species realization with the signs of $A_0$ and a positive equilibrium. The displayed reduced coefficients do not assert a particular finite choice of the two fast row speeds.


#pagebreak()
== F2

The unscaled six-species matrix for the fast lift is

#block[
#set text(size: 9.7pt)
$A_0=mat(-1,0,0,0,0,-96;0,-1,0,0,0,192;0,0,-1,32,0,-512;0,0,0,-1,48,0;64,-32,0,-192,-1,0;0,0,6,0,1,-1)$
]

Eliminating species 6 and then 5 by Schur complementation gives

#block[
#set text(size: 9.7pt)
$B=mat(-6145,3072,-576,18432;12288,-6145,1152,-36864;-32768,16384,-3073,98336;3072,-1536,0,-9217)$
]

$r=(-981802,1964238,-5236894,491525)^top$.

$z=(86,462,2,5)^top$.

Direct substitution verifies $r+B z=0$. The minimum principal minors of $-B$, by increasing order, are $(3073,9217,15361,141582337)$.

The cycle is $12 arrow.r 14 arrow.r 34 arrow.r 23 arrow.r 12$. Its invaders are $(4,3,2,1)$, and $q=(1,3,53,281)^top$.

#block[
#set text(size: 9pt)
#table(
 columns: (0.65fr,3.8fr,1.55fr),
 align: left,
 inset: 4pt,
[*Support $S$*],
[*Resident coordinates $x_S$*],
[*Minimum $H_S$*],
[$12$],
[$(frac(965846,12289),frac(5859534,12289))$],
[$frac(41941960100,12289)$],
[$14$],
[$(frac(10519766,15361),frac(4325381,15361))$],
[$frac(104510998747,15361)$],
[$34$],
[$(frac(66150402,28323841),frac(491525,9217))$],
[$frac(4596536327,9217)$],
[$23$],
[$(frac(3201486,9217),frac(1361762,9217))$],
[$frac(1835217392,709)$]
)
]

#block[
#set text(size: 9pt)
#table(
 columns: (0.5fr,1.8fr,1.8fr,1.4fr),
 align: left,
 inset: 4pt,
[*$S$*],
[*Unique expanding rate*],
[*Other missing rate*],
[*$m_S$*],
[$12$],
[$lambda_4=frac(7185413,12289)$],
[$lambda_3=frac(-2427038,12289)$],
[$frac(95701,12289)$],
[$14$],
[$lambda_3=frac(185044994,15361)$],
[$lambda_2=frac(-11300658,15361)$],
[$frac(43799892,15361)$],
[$34$],
[$lambda_2=frac(3201486,3073)$],
[$lambda_1=frac(-626602,3073)$],
[$frac(913772,439)$],
[$23$],
[$lambda_1=frac(1321046,9217)$],
[$lambda_4=frac(-387096571,9217)$],
[$frac(15882645,9217)$]
)
]

All the displayed resident coordinates, Hurwitz minima and contraction margins are strictly positive.


For $12 arrow.r 14$, the union face is $124$. Its graph has 5 vertices and 7 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,2,4,12,14)$
]

For the target block on $14$, use the diagonal weights $(1,6)$. The leading Sylvester minors of $-D B_(T T)-B_(T T)^top D$ are $(12290,368664)$, all strictly positive.


For $14 arrow.r 34$, the union face is $134$. Its graph has 4 vertices and 4 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,4,14,34)$
]

The target block on $34$ satisfies the same qualitative diagonal Lyapunov criterion.


For $34 arrow.r 23$, the union face is $234$. Its graph has 5 vertices and 6 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,2,4,34,23)$
]

For the target block on $23$, use the diagonal weights $(128,9)$. The leading Sylvester minors of $-D B_(T T)-B_(T T)^top D$ are $(1573120,42471936)$, all strictly positive.


For $23 arrow.r 12$, the union face is $123$. Its graph has 4 vertices and 4 edges. One topological order, including every feasible proper support, is

#block[
#set text(size: 9.6pt)
$(emptyset,2,23,12)$
]

For the target block on $12$, use the diagonal weights $(4,1)$. The leading Sylvester minors of $-D B_(T T)-B_(T T)^top D$ are $(49160,196624)$, all strictly positive.


This certifies the reduced four-saddle cycle. Reverse the two scalar eliminations using the fast-resident construction in the main text. Choose the constant offsets large enough that both critical-graph resident abundances are positive on a compact neighbourhood of this cycle and its positive equilibrium, then choose the row speeds successively large. The attracting slow manifold and the strict face-sink and contraction conditions preserve all four connections and attraction. This yields a six-species realization with the signs of $A_0$ and a positive equilibrium. The displayed reduced coefficients do not assert a particular finite choice of the two fast row speeds.


The regenerated rational record is #raw("proofs/saddle-certificates.json"). Run #raw("python research/six-species-classification/check_saddle_appendix.py") to recompute and compare the record and this appendix. The general connection and attraction implications are the written arguments above; the finite data are exact arithmetic certificates.
