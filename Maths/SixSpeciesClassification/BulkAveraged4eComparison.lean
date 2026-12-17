import Maths.SixSpeciesClassification.BulkAveraged4e

/-! The pointwise affine comparison and original-mass contradiction.
The literal matrix consumer is developed separately; no class theorem is
asserted by these ordered-field comparison lemmas alone. -/
namespace Maths.SixSpeciesClassification.BulkAveraged4eComparison

theorem four_rows_bound (GA B0 K L UA E I M am bm dm cm : ℝ)
    (hGA : 0<GA) (_hB0 : 0<B0) (hK : 0<K) (hL : 0<L)
    (hUA : 0<UA) (hE : 0<E) (hI : 0<I) (_hM : 0<M)
    (ha : 0<am) (hb : 0<bm) (hd : 0<dm) (hc : 0<cm)
    (h4 : bm*B0≤am*UA) (h2 : dm*K≤bm*E)
    (h0 : cm*L≤dm*I) (h1 : am*GA≤cm*M) :
    GA*B0*K*L≤UA*E*I*M := by
  have h42 := mul_le_mul h4 h2 (by positivity) (by positivity)
  have h01 := mul_le_mul h0 h1 (by positivity) (by positivity)
  have htotal := mul_le_mul h42 h01 (by positivity) (by positivity)
  have hscaled : (am*bm*dm*cm)*(GA*B0*K*L)≤(am*bm*dm*cm)*(UA*E*I*M) := by
    nlinarith only [htotal]
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0<am*bm*dm*cm)).mp hscaled

theorem coefficient_gap (alpha GA B0 UA E Ihat M Khat Lhat d f : ℝ)
    (ha : 0<alpha) (hGA : 0<GA) (hB : 0<B0) (hUA : 0<UA)
    (hE : 0<E) (_hI : 0<Ihat) (hM : 0<M)
    (hsource : UA<alpha*GA) (hBcomp : Ihat<B0)
    (hdf : E<d*f) (hK : d*alpha*f*M<Khat) (hL : 1<Lhat) :
    UA*E*Ihat*M<GA*B0*Khat*Lhat := by
  have hkbase := mul_lt_mul_of_pos_right hdf (mul_pos ha hM)
  have hk : alpha*E*M<Khat := by nlinarith only [hkbase,hK]
  have hkpos : 0<Khat := lt_trans (by positivity) hk
  have hkl := mul_lt_mul_of_pos_left hL hkpos
  have hkldiff : 0<Khat*Lhat-alpha*E*M := by nlinarith only [hkl,hk]
  have hs := sub_pos.mpr hsource
  have hb := sub_pos.mpr hBcomp
  have hsum : 0<GA*B0*(Khat*Lhat-alpha*E*M)+
      E*M*(B0*(alpha*GA-UA)+UA*(B0-Ihat)) := by positivity
  have hid : GA*B0*Khat*Lhat-UA*E*Ihat*M=
      GA*B0*(Khat*Lhat-alpha*E*M)+E*M*(B0*(alpha*GA-UA)+UA*(B0-Ihat)) := by ring
  exact sub_pos.mp (hid ▸ hsum)

theorem affine_gap (GA B0 UA E M K0 L0 I0 Kconst Iconst Khat Lhat Ihat c l J : ℝ)
    (hGA : 0<GA) (hB : 0<B0) (hUA : 0<UA) (hE : 0<E) (hM : 0<M)
    (hL : 0<L0) (hKC : 0<Kconst) (hIC : Iconst<0) (hl : 0≤l)
    (hden : 0<1+l*J)
    (hcoef : UA*E*Ihat*M<GA*B0*Khat*Lhat)
    (hk : (1+l*J)*K0=Kconst+l*c*Khat)
    (hi : (1+l*J)*I0=Iconst+l*Ihat)
    (hlhat : Lhat=c*L0) : UA*E*I0*M<GA*B0*K0*L0 := by
  have hconstant : 0<GA*B0*Kconst*L0-UA*E*Iconst*M := by
    have hneg := neg_pos.mpr hIC
    have hpos : 0<GA*B0*Kconst*L0+UA*E*(-Iconst)*M := by positivity
    nlinarith only [hpos]
  have hsum : 0<(GA*B0*Kconst*L0-UA*E*Iconst*M)+
      l*(GA*B0*Khat*Lhat-UA*E*Ihat*M) := by
    exact add_pos_of_pos_of_nonneg hconstant (mul_nonneg hl (sub_pos.mpr hcoef).le)
  have hid : (1+l*J)*(GA*B0*K0*L0-UA*E*I0*M)=
      (GA*B0*Kconst*L0-UA*E*Iconst*M)+l*(GA*B0*Khat*Lhat-UA*E*Ihat*M) := by
    rw [hlhat]
    linear_combination GA*B0*L0*hk-UA*E*M*hi
  have hscaled : 0<(1+l*J)*(GA*B0*K0*L0-UA*E*I0*M) := by rw [hid]; exact hsum
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hden).mp hscaled)

theorem actual_gap (GA B0 UA E M K0 L0 I0 K L I : ℝ)
    (hGA : 0<GA) (hB : 0<B0) (hUA : 0<UA) (hE : 0<E) (hM : 0<M)
    (hK0 : 0<K0) (hL0 : 0<L0) (hK : K0≤K) (hL : L0≤L) (hI : I≤I0)
    (hgap : UA*E*I0*M<GA*B0*K0*L0) : UA*E*I*M<GA*B0*K*L := by
  have hLp : 0<L := lt_of_lt_of_le hL0 hL
  have hk := sub_nonneg.mpr hK
  have hl := sub_nonneg.mpr hL
  have hi := sub_nonneg.mpr hI
  have hgain : 0≤GA*B0*((K-K0)*L+K0*(L-L0))+UA*E*(I0-I)*M := by positivity
  have hid : (GA*B0*K*L-UA*E*I*M)-(GA*B0*K0*L0-UA*E*I0*M)=
      GA*B0*((K-K0)*L+K0*(L-L0))+UA*E*(I0-I)*M := by ring
  have hdiff : 0≤(GA*B0*K*L-UA*E*I*M)-(GA*B0*K0*L0-UA*E*I0*M) := by rw [hid]; exact hgain
  linarith only [hdiff,hgap]

end Maths.SixSpeciesClassification.BulkAveraged4eComparison
