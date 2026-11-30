# What the exact anchor calculations establish

Universal physical-face `Escapes` is still unproved here. These calculations identify genuine obstructions to proposed shortcuts, and verify the actual physical-face statement at the specific counterexample matrices. They do not refute Profile A permanence.

The exact files establish the following distinct facts:

1. `anchor_separator_counterexample.py` refutes the fixed functional `H=GD*GB*L+aij*ID*GB*g2+aij*ID*EB*g5`. The physical mixture on `(1,27,57)` saturates both `(L,g2,g5)` and `(K,g2,g3,g5)`, while the original `g4` remains positive. A separate exact positive functional works on all 63 formal faces of that fixed matrix. A one-parameter `g4` repair is feasible at that instance.
2. `verify_anchor_repair_extensions.py` independently checks the dynamics agent's physical source23 counterexample. Because `g4(23)=0`, this refutes **every** repair `H+tau*g4` at that matrix. The exact mixture on `(23,27,57)` saturates `(L,g2,g4,g5)`, while original `g3` remains positive. A separate exact separator works on all 63 formal faces.
3. The same replay verifies a new terminal44 counterexample to the prescribed `tau=v*k/j`, even after adding any multiple of `g3`, since `g3(44)=0`. All anchor guards hold. Its parameters are `(1/10000,1,1,100000,1,1,1000000,1/5,1/10,2,100,1)`, and the normalized proposed plane has value `-320471092586019499/6747691785907800000`. At this matrix the unrepaired H is already positive on every nonanchor physical proper face; the prescribed repair overcorrects. A separate exact separator again works on all 63 formal faces.
4. `formal_cone_counterexample.py` decisively refutes the stronger all-formal version of `Escapes`. It constructs both a nonpositive mean-growth mixture and an exact zero-growth mixture. Three selected faces have negative resident populations. A separate positive rational functional verifies actual `Escapes` on all 23 physical proper faces of that same matrix. Thus physicality cannot be dropped from the universal problem.

The dynamics agent subsequently found an exact obstruction even to freely choosing both coefficients in `H+tau*g4+rho*g3`; its source is `../structure/flexible-family-counterexamples.json`. The obstruction fixes the original row0/row1 ratio, and does not by itself rule out a fully flexible separator. The first matrix in that report is the input to our independently replayed all-formal counterexample and physical separator.

The latest remaining proposal fixes only the two anchor equalities. With row1 coefficient normalized to one, it sets

```
p2=ID/GD,
p5=ID*EB/(GD*GB),
```

and allows independent nonnegative coefficients `p0,p3,p4`. What remains is a universal existence proof such that the resulting functional is nonnegative at every physical proper face and strictly positive at every physical face with negative row5 rate. The latter strictness is sufficient once a saturated mixture is known to assign positive mass to B27. Numerical feasibility of this three-variable system is diagnostic only.

Finite-dimensional Farkas/Caratheodory reduction would permit a failure certificate supported on at most four actual face constraints in the three free coordinates. That is a finite reduction, not a proof of compatibility: the parameter-dependent physicality guards and the associated determinant-circuit signs still need universal proofs. No such complete circuit classification or universal positive coefficient construction is supplied by these files.

The partial exact identities in `anchor-repair-identities.md` remain valid, with their stated scope. Their missing terminal-sector sign assertion is false for the prescribed repair. No Lean source, previous checkpoint, class verdict, or scientific census was changed by this research.

All three Python replays use exact standard-library rational arithmetic and independently check Gaussian-elimination coordinates by recursive-determinant Cramer identities. The rational positive separators were originally proposed by linear programming, then frozen and verified exactly. No numerical solver is used by the replays.
