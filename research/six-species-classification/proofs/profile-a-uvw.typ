= Completing the optional Profile A family <app-profile-a-uvw>

Allow all three optional interactions in the displayed normalized matrix:
$ M=mat(-1,a,u,0,-b,c;
 -d,-1,e,0,0,v;
 0,0,-1,-f,0,g;
 0,0,h,-1,i,0;
 j,0,0,0,-1,0;
 -k,0,0,-l,-w,-1), quad r=-M bold(1). $
The twelve base magnitudes are strictly positive and $u,v,w>=0$. The three remaining sign classes have $w>0$ and at least one of $u,v$ positive. They are
#table(columns: (1fr, 2fr, 1fr, 1fr, 1fr), inset: 5pt,
  [Optional entries], [Canonical key], [Roots], [Local cuts], [Finite checks],
  [$u,w>0,v=0$], [`3639b0520:140900500`], [8], [10], [8],
  [$v,w>0,u=0$], [`663d12160:440c12000`], [14], [10], [14],
  [$u,v,w>0$], [`5698f2620:440030600`], [15], [16], [15],
)
The corresponding unique displayed-to-canonical permutations are $(5,0,4,1,3,2)$, $(5,0,1,2,3,4)$ and $(5,0,3,1,2,4)$. The first two classes have fourteen interactions and the last has fifteen. The proofs below allow any optional magnitude to vanish, while each exact class certificate binds its own full zero/nonzero pattern.

== The two source arguments with all optional terms

Use the actual-population groups and rates of @app-profile-a-w: source average $S$, terminal average $C$, fixed faces $B=27$, $D=57$, and their original positive masses. The source block is either a nonempty subset of $7,15,23$, or exactly both $23,39$. The terminal block is a nonempty subset of $44,45,46$. These are 49 and seven local families, respectively. Physicality is required only for selected faces.

Keep $P,Q,K,H,L,N$ from that appendix and set
$ q=a e+u, quad theta=c l h-u, quad L_u=L+g k u, quad J_w=k+i j l+j w, \
 N_(u w)=N+u[g k+j i(f+g l)]+j w[c(1+f h)+g u]. $
All except $theta$ are positive. No sign is imposed on $theta$. The actual fixed-face shift is now $p=(q+a v+c)/Q>0$, and
$ B_0=1-p, quad B_4=1-j p, quad B_3=1-h-i j p, \
 G_B=1+(k+j w)p+l(1-B_3)>0, \
 (1+b j+c J_w)G_D=N_(u w)+a(f i j+g J_w)>0. $
The saturated rows therefore force $U_S,E_B>0$.

For the source pool with $S_5=0$, the two strict source bounds and first comparison become
$ E_B=f(B_3-S_3)-S_2, \
 f g_3(S)=(1+f h)S_2+E_B+f i(S_4-B_4), \
 P f i G_A-Q E_B=[f i j q+Q(1+f h)]S_2-Q f g_3(S)>0. $
Thus $S_3,S_4<1$, $G_A/E_B>Q/(P f i)$, and saturation gives $V_C>0$, hence $C_0<1$.

For sources 23 and 39, actual physical face 23 supplies $q_2=1+f-g>0$, and $S_2=q_2+g S_5$. The first comparison is
$ P f i G_A-Q E_B
 =[f i j q+Q(1+f h)]q_2 \
 quad +[f i j(q g+c+a v)+Q f h g]S_5-Q f g_3(S)>0. $
The actual row-3 identity again gives $0<=S_4<B_4<1$. The signs $G_A>0$, $V_C>0$ and $C_0<1$ follow in the same order.

Rows 2,3,5 are unchanged by $u,v$, so both positive-remainder arguments in @app-profile-a-w apply with the newly derived source bounds. In either source regime, writing $T=S_0-C_0$, $X=C_2-S_2$, $Z=C_5-S_5$ and $V=S_4$, they give $X,Z>0$ and $U_S<k T$. The row-0/row-1 comparison strengthens to
$ a G_C=P T+b V+(c+a v)Z+q X-E_C>P T. $
Thus $G_C/U_S>P/(a k)$ and saturation forces $I_D>0$.

With $W=D_4>0$ and $Y=C_1>=0$, actual terminal-to-fixed resident differences give
$ K(j theta G_D-L_u V_C)
 =K N_(u w)W+j a K H Y-j K H E_C>0. $
Because $G_D,V_C,L_u>0$, this identity first forces $theta>0$. Only then divide to obtain $G_D/V_C>L_u/(j theta)$. The fixed-face identity is
$ Q G_B-a J_w I_D=[Q+(c+a v)J_w]D_5>0. $
Multiplying the four strict comparisons contradicts the saturated product bound, since
$ L_u J_w-f i j theta k
 =k L+i j l(1+f h+c k+g h l)+L j w+u k(g J_w+f i j)>0. $
The base-only part is strictly positive, so the proof includes every optional-zero boundary. No additional invasion sign or coefficient threshold is a gate premise.

== The new source 35 regimes

Two support families, appearing on three roots each in the last class, require a different local argument. Let $A$ be the actual equilibrium on face 35, $D$ the actual equilibrium on 57, and $C$ the actual normalized average of a nonempty selection of terminals 44/46. An additional equilibrium $E$ on 53 may be selected. Keep masses $alpha,beta,gamma>0$ and $eta>=0$, with $eta=0$ meaning that face 53 is absent and requires no physicality assumption. If $eta>0$, $E$ is physical. This gives six local support families, of which the complete class coverage uses the two containing both terminals 44 and 46.

Every selected community has species 5 resident. Source $A$ has $A_2=A_3=A_4=0$ and positive $A_0,A_1,A_5$; rows 0,1,5 are resident. Terminal $C$ has $C_0=C_4=0$, $C_2,C_3,C_5>0$ and $C_1>=0$, with rows 2,3,5 resident. The fixed face $D$ has $D_1=D_2=0$ and resident rows 0,3,4,5. If present, $E$ has $E_1=E_3=0$ and resident rows 0,2,4,5.

The positive fixed-face formula above gives $g_2(D)>0$. Saturated mean rows 2 and 0 respectively yield
$ alpha g_2(A)+beta g_2(D)<=0, quad gamma g_0(C)<=0. $
Consequently $g_2(A)<0$ and $g_0(C)<=0$. These signs are conclusions of hypothetical saturation.

Take $F=D$ or, when selected, $F=E$. In both cases $F_1=0$, $F_2,F_3,F_4>=0$, row 5 is resident, and $g_2(F)>=0$. Literal row differences give
$ g(F_5-A_5)=g_2(F)-g_2(A)+F_2+f F_3>0, \
 k(A_0-F_0)=F_5-A_5+l F_3+w F_4>0, \
 g_1(F)=d(A_0-F_0)+A_1+e F_2+v(F_5-A_5)>0. $
Thus both fixed communities contribute positive row-1 growth. No comparison of $E_5$ with one is used, and no unselected physical face 49 is assumed.

For the actual terminal average,
$ g(C_5-A_5)=C_2+f C_3-g_2(A)>0, \
 a g_1(C)=P A_0+q C_2+(c+a v)(C_5-A_5)-g_0(C)>0. $
The last identity preserves the actual terminal coordinate $C_1$. Since $g_1(A)=0$, the saturated row 1 would be
$ beta g_1(D)+gamma g_1(C)+eta g_1(E)<=0. $
The first two terms are strictly positive and the optional last term is nonnegative. This contradiction proves the new local exclusion, including the absent 53 case without an equilibrium assumption on that face.

== Complete certificates and verification scope

The general two-source proof has an exact 225-identity literal-system audit; the source 35 proof has an exact 62-identity audit. Separate generic resident-equation reconstructions, false-identity controls and positive-polynomial checks on every optional-zero boundary verify the algebra and the stated strict signs. The Lean modules #raw("ProfileAUVWExclusion"), #raw("ProfileAUVWSource39") and #raw("ProfileAUVWSource35") prove the actual normalized matrix exclusions. The optional 53 premises are conditional on its positive selected weight. Native compilation, kernel replay and all-declaration standard-axiom audits verify the local theorems.

Complete selected-subset enumeration across the 37 authenticated roots examines 1,363 selections. Existing finite rules exclude 1,327. The remaining 36 are handled by 21 source-pool applications, nine source 23/39 applications and six source 35 applications. The last six consist of supports 35/44/46/57 and 35/44/46/53/57 on three roots each. The central consumer verifies all 36 guarded cuts and 37 exhaustive finite checks, for 73 obligations with no SMT calls. Canonical matrix binding, actual selected-resident guards and exact subset membership remain checked on every application; repeated symbolic theorem verification may be cached only under unchanged source and runtime bindings.

Both classifier modes give the same verdict under all 720 relabellings of each of the three classes.

Normalization at a positive equilibrium leaves a positive speed in each row. Dividing an entire mean-growth row by its speed preserves its sign, so these local exclusions apply to the original realization. Independent row scaling is not asserted to be a single common change of time.

The family theorem in the verification section covers all eight optional sign patterns. For each nonempty choice Lean derives the required root placement for the original boundary measures and applies the corresponding local exclusions.
