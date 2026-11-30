= Coupled source rows and a nested loss pair <app-coupled-sources>

The twelve-interaction class #raw("5ca528420:540408400") admits a short exclusion using all relevant growth rows. In its canonical coordinates, with every letter positive,
$ B=mat(-1,0,0,0,0,-a;
  0,-1,0,0,b,c;
  0,0,-1,d,0,-e;
  0,0,-f,-1,g,0;
  0,-h,0,-i,-1,-j;
  k,0,l,0,0,-1), quad r=-B bold(1). $

Species and support masks are zero based. The mandatory communities are $41,51,60$, optionally accompanied by $45$. Their source is either $22$ with optional $23$, or $54$. These are six exact families. All selected resident coordinates and masses are positive, and the additional strict guard is $g_2 (41)>0$. We prove that their mean growth cannot be componentwise nonpositive.

== The actual source and resident quantities

Set $P=1+a k$, $Q=1+b h$, $p=l/P$. Physical support $51$ has $x_5=1-p$, so $0<p<1$. Define
$ E=d-1-e p, quad D=1+d f+e p, quad U=D-d g, \
 C=b-1+c p, quad L=i(f-g)-1-h-j p, \
 G=1+f+g(i+p(c h+j))/Q. $
The nonresident rates at $41$ are $-C,U,-L$ in rows $1,2,4$; those at $51$ are $-E,G$ in rows $2,3$. The guard gives $U>0$, and $G>0$ directly. Row $2$ of a hypothetical saturated mixture forces $E>0$, hence $d>1$.

For the optional support $45$, put
$ X=U/D, quad A_0=i f-j p, quad B_0=1+h+i g, \
 H=-L+A_0 X, quad C'=C-c p X. $
Its rates in rows $1,4$ are $-C',H$. The identity
$ D H=D(1+h)+i g(1+e p)+j p d g>0 $
also defines a positive algebraic $H$ when $45$ is absent. If $gamma>0$ is the $41$ mass and $delta>=0$ the $45$ mass, row $4$ gives
$ H delta<=L gamma, quad L>=0. $
No virtual face is assumed physical.

Write the actual $60$ populations as $x_2=1+u$, $x_3=1+y$, $x_5=1+z$, $x_4=1+v$. Its nonresident rates are $-D_0=1-a z$ and $R=1+b v+c z$ in rows $0,1$.

For source $22$ with optional $23$, put $q=1$, $s=e-d$, and let $sigma$ be its total mass. Both source communities have $x_2=1+s$ and $x_4-1=(i+c h+j)/Q$. Their row-$3$ rate is $-W$, where in both source modes
$ W=f s-1-g(i+q(c h+j))/Q. $
Row $3$ forces $W>0$, hence $s>0$. The respective row-$5$ rates at $22,23$ are $1-k+l s$ and $P+l s>0$. Thus $k>=1+l s$. The positive $22$ mass and its row-$0$ rate $1+a$ force $D_0>0$.

#block(width: 100%, breakable: false)[
For source $54$, put $q=1-x_5 (54)$ and $s=x_2 (54)-1=e q-d$. Its exact formulas give
$ q=(k+l d)/(1+e l)>0, quad s=(e k-d)/(1+e l), \
 x_4 (54)-1=(i+q(c h+j))/Q, quad q=k-l s. $
]

Physical $x_5 (54)>0$ implies $q<1$. Row $3$ again forces $W>0$ and $s>0$. Its row-$0$ rate is $1+a q>0$, so $D_0>0$ also in this branch.

The actual resident equations at $60$ are
$ l u=k+z, quad d y=u+e z, quad g v=y+f u, \
 h=v+i y+j z. $
Since $D_0>0$, we have $z>1/a>0$, and then $u,y,v>0$. Combining the last equation with $L>=0$ gives
$ i(f-g-y)=1+v+j(z+p)+L>0. $
Hence $f>g+y$ and $v>u$. In the first source branch, $k>=1+l s$ yields $u>s$; in the second, $l(u-s)=z+q>0$. Therefore both branches satisfy $q,s>0$, $v>u>s$, and $z>0$.

Set $Z=z-p u$ and $J=q+p s$. The exact identity $k D_0=P Z$ gives $Z>0$, so $z>p u>p s$. The positive combination of growth rows $5+k times 0$ has value $P J$ at every selected source, $-k D_0$ at $60$, and zero at $41,45,51$. Consequently, writing $zeta>0$ for the $60$ mass,
$ J sigma<=Z zeta. $ <eq-coupled-source-compression>
This retains both actual source inequalities.

== Two strict comparisons

Now $R>0$. Row $1$ says $R zeta<=C gamma+C' delta$. Since $X>0$ and $C'<C$, this forces $C>0$. Direct expansion gives
$ Q(R G-C W)=Q[(1+f)R-(f s-1)C] \
  +g i(R+C)+g(c h+j)(p R+q C), $
where $R+C=b(1+v)+c(z+p)>0$. The remaining bracket has the positive decomposition
$ (1+f)R-(f s-1)C \
 =f(1+s)+b[f(v-s)+v+1]+c[f(z-p s)+z+p]>0. $
Thus $R G>C W$. The actual coordinate identities also imply
$ d y J-Z E=u q+z s+z(1+e p)+p s d y+p u E>0. $
Every factor used below is now positive.

== The nested loss pair, including its weak boundary

Since $L=A_0-B_0>=0$ and $B_0>0$, $A_0>0$. Also $f-g>y$ yields $U>d y$. The compensated identity
$ D H-A_0 d y=D(1+v)+i(1+e p)(y+g) \
  +j[D z+d p(g+y)]>0 $
uses only $h=v+i y+j z$. Let $I=C A_0-c p L$. At the row-$4$ endpoint,
$ C H+C' L=X I, quad
 (C+C' L/H)/U=I/(D H)<C/(d y). $
Here $I<=C A_0$ and $D H>A_0 d y>0$; no sign of $I$ or $C'$ is prescribed. The other endpoint satisfies $C/U<C/(d y)$. 

#block(width: 100%, breakable: false)[
Affine interpolation for $0<=delta/gamma<=L/H$ therefore gives
$ C gamma+C' delta<C U gamma/(d y). $
]

If $L=0$, row $4$ forces $delta=0$ and the first endpoint alone proves the claim. There is no division by $L$ and no nonzero-invasion assumption.

Finally, with $epsilon>0$ the $51$ mass, the remaining growth rows give
$ U gamma<=E epsilon, quad G epsilon<=W sigma, \
 R zeta<=C gamma+C' delta. $
Combining these with the source compression inequality and the strict nested bound yields
$ d y J R G<C E W Z. $
But $R G>C W$ and $d y J>Z E$ give the reverse strict inequality. This contradiction proves all six exact support exclusions.

== Verification scope

The standard-library verifier reconstructs all seven actual face determinants and resident equations and checks 81 polynomial identities. An independent rational reconstruction checks 55 identities, while 186 malformed or missing-guard fixtures test the dispatch. Complete fresh coverage has ten roots and 19 obligations: six analytic applications, eleven arithmetic refutations checked by Z3 and proof-checking cvc5, and two finite sign exclusions. The concrete sign deductions above and the dynamical reduction retain their written proof status; these arithmetic checks are not described as an end-to-end Lean proof.
