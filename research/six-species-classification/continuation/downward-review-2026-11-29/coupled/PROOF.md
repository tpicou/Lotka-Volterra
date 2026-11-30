# Two-gap source mixtures at the deleted coefficients

The eight profiles in the gate admit the local exclusion below. The three
`c=0` profiles and three of the `j=0` profiles have `m=0,t>0`. The last two
have `j=t=0,m>0`. The gate binds the precise signs of `n,o` for each key.

Use the normalized matrix with rows
`(-1,0,m,0,0,-a)`, `(0,-1,0,0,b,c)`, `(0,0,-1,d,0,-e)`,
`(0,0,-f,-1,g,-n)`, `(t,-h,-o,-i,-1,-j)`, and `(k,0,l,0,0,-1)`.
Write its growth rates as `A(x−1)`. A selected family contains 51 and 60,
one of {22}, {22,23}, {54}, and one of {41}, {41,45}, {57}. Every resident
on a selected support has positive abundance. The two sectors containing
41 also require positive actual row-2 growth at 41. Assume positive selected
weights and nonpositive means in each row.

## Deductions from selected populations

Use the coefficient definitions of the original proofs, with
`P=1+ak`, `Q=1+bh`, `p=(l+km)/P`, `F=f+np`, `j̄=j+at`,
`D=1+dF+ep`, `E=d−1−ep`, `U=D−dg`, `C=b−1+cp`, and
`L=i(F−g)−1−h−j̄p−o`. Put `v₀=0` at 41 and `v₀=x₄(57)>0` at 57,
and write `C_eff=C−bv₀`, `U_eff=U+dgv₀`. Positive abundance at 51 gives
`x₅(51)=1−p>0` and hence `0<p<1`. At 41 the guard gives `U_eff>0`. At 57,
`(1+ig)(F−g+gv₀)=F+g(h+j̄p+o)>0` gives `U_eff>0`. Mean row 2 now gives
`E>0` and `d>1` in either sector.

At 22/23 put `q=1,s=e−d`. At 54 put `q=1−x₅(54),s=x₂(54)−1=eq−d`.
In both branches `s>−1` and `e(q−p)=1+s+E>0`; hence `q>p` and
`J=q+ps>0`. At 54 resident row 5 gives `q=k−ls`. At 22/23 mean row 5
gives `k≥1+ls`, since the growth at 23, when selected, is `P(1+ps)>0`.

Let `G=g₃(51)>0` and let `W` denote the largest actual source row-3 loss
for the selected source branch. At 22/23 the 23 loss is smaller by
`gt(1+a)/Q`, so `G ε ≤ W σ` for the 51 weight `ε` and total source weight
`σ`. In particular `W>0`. If `t=0`, the loss is
`(f+go/Q)s−1−nq−g[i+q(ch+j)]/Q`, so `s>0` even at `j=0`.
At positive `t` the reasoning uses only `s>−1`.

Write `u,y,v,z` for the actual 60 abundances above 1, in rows 2,3,4,5.
The 22 or 54 row-0 gain `1+aq+ms` is positive since either `m=0` or
`s>0`. The 23 row-0 rate is zero. Hence 60 must have positive row-0 loss
`D₀=az−mu−1`. For `m=0`, first `z>0`, then `lu=k+z` gives `u>0`.
For `m>0`, actual row-0 abundance on the selected 41 or 57 gives
`P+al−m>0`. The identity `D₀=(al−m)u−P` and physical `u>−1` force
`al−m>0` and then `u>0`. In both cases `PZ=kD₀>0` with `Z=z−pu`,
so `z>0`. Resident equations `dy=u+ez` and `gv=y+Fu+nZ` give `y,v>0`.
The two source row-5 relations above also give `u>s`, hence `z>ps`.
The positive row combination row5 + k row0 gives `Jσ≤Zζ` for the 60
weight `ζ`. The exact identity

    dy J − Z E = u(J+pE) + z(1+s)(1+ep) > 0

holds at either source, including negative `s`.

## Compensation by the middle populations

Put `R=1+bv+cz>1`. In the 41 sector use weights `γ>0` at 41 and
`δ≥0` at 45, zero when absent. Set `A₀=iF−j̄p−o`, `X=U/D>0`,
`H=−L+A₀X`, and `C′=C−cpX`. The exact formula
`DH=D(1+h)+ig(1+ep)+(j̄p+o)dg>0` shows that mean row 4 implies
`L≥0`, `Hδ≤Lγ`. The actual terminal row 4 gives

    i(F−g−y) = 1+v+o(1+u)+j(z+p)+t(1+ap)+L > 0.

Thus `F>g+y`, `U>dy`, and `v>u`. Row 1 gives
`Rζ≤Cγ+C′δ`. Since `C′≤C`, this forces `C>0` also at `c=0`, where
`C′=C`. For the endpoint `δ/γ=L/H`, use

    DH−A₀dy = D(1+v)+i(1+ep)(y+g)+j[Dz+dp(g+y)]
                +o[Du+d(g+y)]+t[D+adp(g+y)] > 0.

Here `A₀=L+1+h+ig>0`. Since `I=CA₀−cpL≤CA₀`, the exact ratio
`(C+C′L/H)/U=I/(DH)` is strictly below `C/(dy)`. At the zero endpoint
`C/U<C/(dy)`. Affinity covers all `0≤δ/γ≤L/H`, including `L=0`, and
gives `Rζ<CUγ/(dy)`.

In the 57 sector row 1 gives `Rζ ≤ C_eff · γ`, so `C_eff>0`. With
`Δ=F−g+gv₀−y`, the resident middle and terminal equations give

    (1+ig)Δ = (F+go)(1+u)+nZ+gj(z+p)+gt(1+ap) > 0.

The first term is strictly positive even when both `j=t=0`. Consequently
`U_eff>dy`, `F>g(1−v₀)`, and `g[v−(1−v₀)u]=y+nZ+u(F−g+gv₀)>0`.

## The source comparison and the contradiction

In both sectors `A = R − C_eff · s > 1`. For `s<0` this follows from `C_eff>0,R>1`.
For `s≥0`, write `A=1+s+b[v−(1−v₀)s]+c(z−ps)`. The term in square
brackets is positive by the middle comparisons and `u>s` if `v₀≤1`,
and by `v>0` if `v₀>1`.

Let `h₀=v+ou+iy+jz>0` and `Q₀=1+bh₀`. The actual source-gap identity
in the positive-`t` proof reads `Q(RG − C_eff · W) = Δ₀+tΔ₁`. The same expression
at `t=0` follows from the original source identity, also when `m>0`.
Its constant term

    Δ₀ = Q₀(FA + R + C_eff) + gi(R + C_eff)
         + g(ch₀+j)(pR + q · C_eff) + goA + C_eff · nJQ₀

is positive in every profile. For `t>0` the coefficient is

    Δ₁ = b(FA + R + C_eff) + b · C_eff · nJ + g[pR(c+a) + C_eff · (cq−1)].

For `cq≥1` every term is nonnegative and the first is positive.
For `cq<1`, we have `cp≤cq<1`; equality in the first inequality
occurs at `c=0`. Hence `C_eff=b(1−v₀)−1+cp<b(1−v₀)`. Since
`F>g(1−v₀)` in both sectors, `bFA > g · C_eff`. This absorbs the entire
negative term of the slope. Thus `RG > C_eff · W` throughout.

At 57 the positive mean-row inequalities give
`J · U_eff · RG ≤ ZE · C_eff · W`. At 41 the nested row-1 bound gives
`JdyRG<ZECW`, where `C_eff=C`. Both contradict `dyJ>ZE` and `RG > C_eff · W`.

The Python replay checks the original 86, 18, and 95 polynomial identities.
For each reviewed literal matrix it independently computes the eight face
determinants and six strictly positive coefficient witnesses by exact
integer expansion. The standalone Lean file proves the 57 compensation at
`j=0`, the source increment at `c=0`, and the weak `C′≤C` row-1 argument.
The class-level finite exhaustion is recorded by the central consumer.

Run `python check.py` in this directory for the exact algebra and selector controls.
To check the three lemmas with Lean 4.34.1 and mathlib, set `LEAN_PATH` to the
repository's mathlib dependency paths and add `--lean /path/to/lean`.
[Three-input theorem](../../finish-series-2026-11-27/COUPLED-EXTENSION.md),
[actual 57 theorem](../../finish-series-2026-11-27/other-twelve/COUPLED-57.md),
[positive-t theorem](../../finish-series-2026-11-27/other-twelve/COUPLED-T.md),
replay results.
