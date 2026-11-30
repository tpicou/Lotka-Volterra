# H14 deletion minima with positive row 3 input from species 1

The two canonical classes (709c22518:600422010) and (54c4b0628:548010200) admit the same local exclusion. Use the following normalized matrix in zero-based displayed species coordinates and growth vector (M(x-1)).

~~~text
-1  0  0  0  0 -a
 0 -1  0  0  b  0
 0  0 -1  d  0 -e
 0  w -f -1  g -n
 t -h -o -i -1 -j
 k  0  l  0  0 -1
~~~

The proof allows nonnegative n,o,j, with all remaining magnitudes strictly positive. The first key has o positive and n=j=0, the second n positive and o=j=0. Their displayed-to-canonical maps are (1,0,5,3,4,2) and (0,1,2,4,3,5), respectively. The independent local gate verifies both literal matrices and these maps.

Every family contains 51 and 60, one source group {22}, {22,23}, or {54}, and one middle group {41}, {41,45}, or {57}. All selected residents and all selected weights are strictly positive. Require actual row-2 growth at 41 positive when 41 is present. Suppose all six mean growth rates are nonpositive. Let σ be the total source weight, γ the weight at 41 or 57, δ the 45 weight (zero when absent), ε the weight at 51 and ζ the weight at 60.

## Terminal and source populations

Set P=1+ak, Q=1+bh, p=l/P, F=f+np, j̄=j+at, and g_hat=g+bw. Face 51 has x₅=1−p, hence 0<p<1. At 22/23 put q=1, s=e−d. At 54 put q=1−x₅, s=x₂−1=eq−d. At 54, q=(k+ld)/(1+el)>0. In either case 1+s>0 is an actual source abundance. Source row 0 equals 1+aq>0 on 22 or 54 and zero on 23. Since every source sector contains 22 or 54, mean row 0 forces the 60 loss D₀=az−1>0, where x₂,x₃,x₄,x₅ at 60 are 1+u,1+y,1+v,1+z. Its resident equations are

~~~text
lu=k+z,   dy=u+ez,   gv=y+Fu+nZ+w,   h=v+ou+iy+jz+t,
PZ=kD₀,   Z=z−pu.
~~~

Thus z,u,y,v,Z are strictly positive. At 22/23 row 5 gives k≥1+ls because the 23 gain P(1+ps) is positive whenever selected. At 54 the resident equation gives q=k−ls. Either source relation implies u>s. These deductions use 1+s>0 and q>0 before making any claim about E=d−1−ep.

Write D=1+dF+ep, U=D−d(g+w), C=b−1, A₀=iF−j̄p−o and L=i(F−g−w)−1−h−j̄p−o. In the 41 sector set v₀=0; in the 57 sector let v₀=x₄(57)>0. Write U_eff=U+dgv₀ and C_eff=C−bv₀. The 60 row-1 gain is R=1+bv>0. At 41 and 45 row 1 has the same loss C. At 57 its loss is C_eff. Hence mean row 1 gives C_eff>0 in either case. In particular 1−v₀>0 follows from C_eff=b(1−v₀)−1>0.

## Both middle sectors

At 41 the losses in rows 1 and 4 are C and L, and the row-2 gain is U. At 45 row 4 has gain H, with

~~~text
D H = D(1+h)+i(g+w)(1+ep)+(j̄p+o)d(g+w)>0.
~~~

This expression is positive even for an unoccupied, possibly nonphysical 45. Saturated row 4 gives L≥0 and Hδ≤Lγ. The terminal resident row 4 implies

~~~text
i(F−g−w−y)=1+v+o(1+u)+j(z+p)+t(1+ap)+L>0.
~~~

Consequently U>dy. Furthermore A₀=L+1+h+i(g+w)>0 and

~~~text
DH−A₀dy = D(1+v)+i(1+ep)(y+g+w)
          +j[Dz+dp(g+w+y)]+o[Du+d(g+w+y)]+t[D+adp(g+w+y)] > 0.
~~~

The face equations also give DH+DL=A₀U. Therefore
C(1+L/H)/U=CA₀/(DH)<C/(dy). Since C>0 and δ/γ≤L/H, mean row 1 yields Rζ≤C(γ+δ)<CUγ/(dy). The bound includes L=0.

At 57 the resident equation gives (1+ig)v₀+L=0. Put Δ=F−g−w+gv₀−y. Combining this equation with both actual 60 rows gives

~~~text
(1+ig)Δ=(F+go)(1+u)+nZ+gj(z+p)+gt(1+ap)>0.
~~~

The new w cancels between the middle and terminal equations. Thus U_eff−dy=1+ep+dΔ>0. Mean row 1 gives Rζ≤C_eff γ in this sector.

In both sectors we now have F−g+gv₀>w+y>0 and U_eff>dy>0. Mean row 2 gives U_eff γ≤E ε, so E>0. Since e(q−p)=1+s+E>0, J=q+ps>q−p>0. The positive combination row5+k·row0 yields Jσ≤Zζ. From dy=u+ez and s=eq−d one obtains

~~~text
dy J−ZE=u(J+pE)+z(1+s)(1+ep)>0.
~~~

## Bounding the new row-3 input

On the sources and face 51, resident row 1 gives x₁−1=b(x₄−1). Thus g_hat=g+bw is the coefficient multiplying x₄−1 in their row-3 growth. On the middle and terminal faces x₁=0 and the same input supplies the constant −w in row 3. The source loss W and 51 gain G are determined by

~~~text
QG=Q(1+F)+g_hat(i+j̄p+o)>0,
QW=(Fs−1−nJ)Q−g_hat(i+qj−os−t).
~~~

W is the actual loss at 22 or 54. At 23 the loss is smaller by g_hat·t(1+a)/Q. Hence mean row 3 implies G ε≤W σ and W>0.

Write A=R−C_eff·s and g_hat=g+bw. The added positive input requires the stronger bound gA>g_hat. For s<0,
gA−g_hat=b(gv−w)−g C_eff s>0 by the terminal row-3 equation. For s≥0 one has

~~~text
gA−g_hat = gs+b[g(v−(1−v₀)u)−w+g(1−v₀)(u−s)].
~~~

The first difference in square brackets equals y+nZ+u(F−g+gv₀)>0 by terminal row 3. The last term is positive since 1−v₀>0 and u>s. This proves the stronger bound in both branches. Since bF−g C_eff=b(F−g+gv₀)+g>0, it implies bFA>g_hat·C_eff, by the exact identity

~~~text
g(bFA−g_hat·C_eff)=bF(gA−g_hat)+g_hat(bF−g C_eff)>0.
~~~

To compare the actual gains put h₀=v+ou+iy+jz and Q₀=1+bh₀. Expansion gives Q(RG−C_eff·W)=Δ₀+tΔ₁, with

~~~text
Δ₀ = Q₀(FA+R+C_eff)+g_hat·i(R+C_eff)
     + g_hat·j(pR+q·C_eff)+g_hat·oA+C_eff·nJQ₀,
Δ₁ = (bFA−g_hat·C_eff)+b(R+C_eff)+b·C_eff·nJ+g_hat·pRa.
~~~

Both expressions are strictly positive, so RG>C_eff·W. The 57 weight inequalities give J·U_eff·RG≤ZE·C_eff·W, contradicting U_eff>dy, dyJ>ZE and RG>C_eff·W. At 41 the strict compensated row-1 bound gives JdyRG<ZECW, contradicted by the same two strict products with C_eff=C. This exhausts the nine displayed families.

The exact integer check reconstructs the eight faces, including every selected resident's bordered Cramer numerator. It verifies the source loss difference, both middle compensations, the strengthened source margin and the two strict product identities. Full class coverage requires the independent finite replay in the public consumer.
