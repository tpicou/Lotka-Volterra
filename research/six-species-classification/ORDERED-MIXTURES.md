# Shared abundance orders in boundary mixtures

Consider a six-species Lotka–Volterra system with negative diagonal, a strictly positive equilibrium and an interaction sign pattern in the project’s admissible class. Write \(x^S\) for the equilibrium on support \(S\), and \(\lambda_i(S)=r_i+\sum_j a_{ij}x^S_j\) for its invasion rate. The boundary-component test asks whether some species has strictly positive mean invasion for each mixture of boundary equilibria. The coefficients of a mixture are positive on its active supports \(V\) and sum to one. The replay enumerates every nonempty choice of \(V\) within each candidate recurrent component.

### The common mean and covariance

Let \(\mu_i=\sum_{S\in V}w_S x_i^S\), \(b_i=\sum_{S\in V}w_S\lambda_i(S)\), and \(C_{ij}=\sum_S w_S x_i^S x_j^S-\mu_i\mu_j\). Affinity gives \(b_i=r_i+\sum_j a_{ij}\mu_j\). Multiplying the equilibrium identity \(x_i^S\lambda_i(S)=0\) by \(w_S\), summing and subtracting \(\mu_i b_i\) gives

\[
\sum_j a_{ij} C_{ij}=-\mu_i b_i .
\]

Suppose all \(b_i\leq0\). Any species with positive variance \(C_{ii}\) has a strictly negative diagonal contribution \(a_{ii}C_{ii}\), so it must receive a strictly positive off-diagonal contribution \(a_{ij}C_{ij}\). Its source also has positive variance. Two expressions bound the possible signs of this covariance,

\[
C_{ij}=\sum_S w_S(x_i^S-\mu_i)(x_j^S-\mu_j)
=\tfrac12\sum_{S,T}w_Sw_T(x_i^S-x_i^T)(x_j^S-x_j^T).
\]

A strictly positive or strictly negative covariance therefore requires at least one product of that sign in **each** sum. Covariance symmetry identifies the sign used by both directions of a reciprocal interaction. These identities and the strict comparisons for a positive-weight mean are formalized in [Covariance.lean](../../Maths/SixSpeciesClassification/Covariance.lean).

### A finite linear relaxation

Divide each interaction row and its intrinsic rate by the magnitude of its diagonal entry. This leaves every equilibrium equation and every invasion sign valid. Write \(x_j^U\) at all active supports, at every support on the designated realized cycle, at the origin, and at the positive equilibrium. Add a common node for \(\mu\). At an ordinary node enforce its support exactly. The positive coordinates of the mean are exactly those that occur in the union of the active supports. In the optional expanded query, add every support whose resident coordinates are certified strictly positive by the project's principal-minor signs.

For each positive magnitude \(d_{ij}=|a_{ij}|/|a_{ii}|\), introduce independent linear variables \(u_{ij}^U\) to represent \(d_{ij}x_j^U\). Their order across **all** nodes agrees with the order of the corresponding abundances, since the same strictly positive factor multiplies every value in this column. For each pair of nodes impose both strict comparison equivalences, preserving equalities as well. Zero abundance has zero scaled input. The diagonal has unit magnitude.

Use these inputs to impose the normalized affine growth equations, resident growth zero, the known strict-positive and weak-nonpositive missing-species growth signs, and nonpositive growth at the mean. For both each abundance coordinate and each growth coordinate, require that some active support lies above its mean exactly when another lies below. Positive weights imply this even when all values coincide. The projected-mean setting also imposes these bounds on every signed sum of two or more scaled inputs within one interaction row and on the pairwise sums and differences of abundances. Each projection is affine and therefore has the same positive mixture weights. Finally impose the common covariance signs, their two comparison witnesses, and an incoming strictly positive contribution for every variable species.

Every true saturated mixture, with its actual normalized inputs, means and covariance signs, satisfies this rational linear-arithmetic formula. An unsatisfiable query thus excludes the mixture on its current stratum. A satisfying assignment leaves the mixture undecided because the linear ordering constraints allow inputs beyond actual products.

### Common logarithmic scales

For a positive abundance write \(e_j^S=\log_2 x_j^S\), and for every nonzero coefficient write \(k_{ij}=\log_2 d_{ij}\). The normalized diagonal has \(k_{ii}=0\). At every sampled node the logarithm of the corresponding positive input is \(e_j^S+k_{ij}\). Across a pair of nodes \(S,T\), the same \(k_{ij}\) also gives
\[
\log_2|u_{ij}^S-u_{ij}^T|=k_{ij}+\log_2|x_j^S-x_j^T|
\]
whenever the abundance difference is nonzero. A difference from a zero abundance reuses the positive coordinate's logarithm. Other zero differences impose no logarithmic constraint.

The solver needs only linear arithmetic. For positive values \(u,v\) and their logarithmic witnesses \(p,q\), comparisons of \(u,v\) agree with comparisons of \(p,q\). Comparisons of \(2u,v\) agree with comparisons of \(p+1,q\). The query applies the comparisons at factors \(1/2,1,2\) to positive inputs and abundances, and at factor \(1\) to guarded distances. Each coefficient uses one logarithmic gain across all its nodes and differences. Every true ecological realization supplies all of these witnesses simultaneously. The identities that justify the construction are formalized in [OrderedScales.lean](../../Maths/SixSpeciesClassification/OrderedScales.lean). The [linear query generator](ordered_log_scales.py) implements the selected comparisons.

The eleven-interaction class with support mask `66a908420` and negative mask `62808000` is universally permanent. The whole-class verifier regenerated its candidate cycles, constructed the compatible components, and certified all their nonempty active strata. It needed 90 two-solver refutations. An additional [receipt table](ordered-log-receipts.tsv) identifies 90 distinct logarithmic formulas by the original root index, the active supports and the hash of the complete SMT input. The [receipt checker](check_ordered_log_receipts.py) reconstructs each formula and its component from the original graph and submits it to Z3 and proof-checking cvc5.

### Reproduction

The replay regenerates complete cycle lists for the exact pattern with the project's C# itinerary scanner in `portfolio-closure` mode and a work limit of 120,000. It propagates the principal-minor growth signs. Each excluded root in the settings must fail a separate feasibility-only query in both solvers before its removal. That query uses the support equilibria, shared orders and affine growth equations alone, with no barycenter or saturation condition. The component test rejects any proper-carrier cycle that still survives. The [proper-carrier table](proper-cycle-orders.tsv) and its [independent checker](check_proper_cycle_orders.py) audit the historical 680-class frontier. Of its 680 regenerated cycle lists, two require the extended budget of 5,000,000 visits. After principal-sign propagation, 41 patterns contain 74 proper-carrier candidate roots. Both solvers exclude all 74 before component assembly. It joins compatible overlapping cycles, enumerates active supports, and tries the established portfolio and mixture identities, the covariance graph, and the pair-cycle and single-gainer transfer proofs. On a positive-weight stratum each active support is feasible, so the resident-deletion invasion signs are strictly positive there. The replay can propagate those signs and use these supports as additional positive bases. Every needed ordered-mixture query must return `unsat` in both Z3 and cvc5. The cvc5 run enables proof checking. A strictly saturated rational attracting-cycle control must return `sat` in both solvers. Independent self-limited species give an `unsat` control.

Compile `AnchorScopes.cs`, `AnchoredItineraries.cs` and `AnchorArithmetic.cs` with entry point `AnchorScopes` and a reference to `System.Numerics`. In an environment with the cvc5 Python package, run the following from this directory, substituting the scanner and Z3 executable paths.

```sh
python check_ordered_mixtures.py --scope-command mono /tmp/AnchorScopes.exe --z3 /path/to/z3 --workers 3
python check_ordered_log_receipts.py --scope-command mono /tmp/AnchorScopes.exe --z3 /path/to/z3 --workers 3
```

The [canonical lookup](ordered-mixtures.tsv) and [proof settings](ordered-mixture-proofs.tsv) must contain exactly the same pattern keys. The [query generator](ordered_mixtures.py) and the [independent replay](check_ordered_mixtures.py) are separate from the finite search used to discover these cases.

### Replay the reader-guide class

From `research/six-species-classification`, use Python with the cvc5 bindings, the Z3 executable, and the three C# sources in this directory. The repository CI pins cvc5 1.4.2 and z3-solver 5.4.1.0. In a Python environment with these packages installed and `z3` on the command path, the Mono commands are

```sh
mcs -optimize+ -r:System.Numerics -main:AnchorScopes -out:/tmp/lv-reader-scopes.exe AnchorScopes.cs AnchoredItineraries.cs AnchorArithmetic.cs
python check_ordered_mixtures.py --case 369c22320:248022000 --z3 z3 --scope-command mono /tmp/lv-reader-scopes.exe
```

On Windows with the .NET Framework compiler, run

```powershell
$scanner = Join-Path $env:TEMP 'lv-reader-scopes.exe'
& "$env:WINDIR\Microsoft.NET\Framework64\v4.0.30319\csc.exe" /nologo /optimize+ /main:AnchorScopes /r:System.Numerics.dll "/out:$scanner" AnchorScopes.cs AnchoredItineraries.cs AnchorArithmetic.cs
python check_ordered_mixtures.py --case 369c22320:248022000 --z3 z3 --scope-command $scanner
```

The replay checks the solver controls, regenerates the four records and reports 2, 1, 4 and 2 two-solver queries respectively. Omitting `--case` replays the entire ordered-mixture table. [Worked class](readers-guide.md) · [Checker](check_ordered_mixtures.py) · [Case manifest](ordered-mixture-proofs.tsv)
