import Maths.SixSpeciesClassification.BulkDistinctDefinitions

namespace Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

def n0 (a E f g l u z s w : ℝ) : ℝ := a


def c0_0 (f g l u s : ℝ) : ℝ := (1)


def p0 (a E f g l u z s w : ℝ) : ℝ := (c0_0 f g l u s)*(a)


def n1 (a E f g l u z s w : ℝ) : ℝ := E


def c1_0 (f g l u s : ℝ) : ℝ := (1)


def p1 (a E f g l u z s w : ℝ) : ℝ := (c1_0 f g l u s)*(E)


def b2 (f g l u s : ℝ) : ℝ := f


def b3 (f g l u s : ℝ) : ℝ := g


def b4 (f g l u s : ℝ) : ℝ := l


def b5 (f g l u s : ℝ) : ℝ := u


def n6 (a E f g l u z s w : ℝ) : ℝ := z


def c6_0 (f g l u s : ℝ) : ℝ := (1)


def p6 (a E f g l u z s w : ℝ) : ℝ := (c6_0 f g l u s)*(z)


def b7 (f g l u s : ℝ) : ℝ := s


def n8 (a E f g l u z s w : ℝ) : ℝ := w


def c8_0 (f g l u s : ℝ) : ℝ := (1)


def p8 (a E f g l u z s w : ℝ) : ℝ := (c8_0 f g l u s)*(w)


def b9 (f g l u s : ℝ) : ℝ := 1


def n10 (a E f g l u z s w : ℝ) : ℝ := (b9 f g l u s) + (n1 a E f g l u z s w)


def c10_0 (f g l u s : ℝ) : ℝ := (b9 f g l u s)


def c10_1 (f g l u s : ℝ) : ℝ := (c1_0 f g l u s)


def p10 (a E f g l u z s w : ℝ) : ℝ := (c10_0 f g l u s)*(1) + (c10_1 f g l u s)*(E)


def b11 (f g l u s : ℝ) : ℝ := (b9 f g l u s) + (b2 f g l u s)


def b12 (f g l u s : ℝ) : ℝ := (b9 f g l u s) + (b5 f g l u s)


def b13 (f g l u s : ℝ) : ℝ := (b9 f g l u s) + (b7 f g l u s)


def b14 (f g l u s : ℝ) : ℝ := (b4 f g l u s) * (b3 f g l u s)


def b15 (f g l u s : ℝ) : ℝ := (b11 f g l u s) + (b14 f g l u s)


def n16 (a E f g l u z s w : ℝ) : ℝ := (b11 f g l u s) * (n8 a E f g l u z s w)


def c16_0 (f g l u s : ℝ) : ℝ := ((b11 f g l u s)*(c8_0 f g l u s))


def p16 (a E f g l u z s w : ℝ) : ℝ := (c16_0 f g l u s)*(w)


def n17 (a E f g l u z s w : ℝ) : ℝ := (b15 f g l u s) + (n16 a E f g l u z s w)


def c17_0 (f g l u s : ℝ) : ℝ := (b15 f g l u s)


def c17_1 (f g l u s : ℝ) : ℝ := (c16_0 f g l u s)


def p17 (a E f g l u z s w : ℝ) : ℝ := (c17_0 f g l u s)*(1) + (c17_1 f g l u s)*(w)


def n18 (a E f g l u z s w : ℝ) : ℝ := (n0 a E f g l u z s w) + (b7 f g l u s)


def c18_0 (f g l u s : ℝ) : ℝ := (b7 f g l u s)


def c18_1 (f g l u s : ℝ) : ℝ := (c0_0 f g l u s)


def p18 (a E f g l u z s w : ℝ) : ℝ := (c18_0 f g l u s)*(1) + (c18_1 f g l u s)*(a)


def n19 (a E f g l u z s w : ℝ) : ℝ := (n18 a E f g l u z s w) * (n17 a E f g l u z s w)


def c19_0 (f g l u s : ℝ) : ℝ := ((c18_0 f g l u s)*(c17_0 f g l u s))


def c19_1 (f g l u s : ℝ) : ℝ := ((c18_0 f g l u s)*(c17_1 f g l u s))


def c19_2 (f g l u s : ℝ) : ℝ := ((c18_1 f g l u s)*(c17_0 f g l u s))


def c19_3 (f g l u s : ℝ) : ℝ := ((c18_1 f g l u s)*(c17_1 f g l u s))


def p19 (a E f g l u z s w : ℝ) : ℝ := (c19_0 f g l u s)*(1) + (c19_1 f g l u s)*(w) + (c19_2 f g l u s)*(a) + (c19_3 f g l u s)*(a*w)


def b20 (f g l u s : ℝ) : ℝ := (b4 f g l u s) * (b11 f g l u s)


def b21 (f g l u s : ℝ) : ℝ := (b20 f g l u s) * (b13 f g l u s)


def n22 (a E f g l u z s w : ℝ) : ℝ := (n19 a E f g l u z s w) + (b21 f g l u s)


def c22_0 (f g l u s : ℝ) : ℝ := (c19_0 f g l u s) + (b21 f g l u s)


def c22_1 (f g l u s : ℝ) : ℝ := (c19_1 f g l u s)


def c22_2 (f g l u s : ℝ) : ℝ := (c19_2 f g l u s)


def c22_3 (f g l u s : ℝ) : ℝ := (c19_3 f g l u s)


def p22 (a E f g l u z s w : ℝ) : ℝ := (c22_0 f g l u s)*(1) + (c22_1 f g l u s)*(w) + (c22_2 f g l u s)*(a) + (c22_3 f g l u s)*(a*w)


def n23 (a E f g l u z s w : ℝ) : ℝ := (n10 a E f g l u z s w) * (n22 a E f g l u z s w)


def c23_0 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(c22_0 f g l u s))


def c23_1 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(c22_1 f g l u s))


def c23_2 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(c22_0 f g l u s))


def c23_3 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(c22_1 f g l u s))


def c23_4 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(c22_2 f g l u s))


def c23_5 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(c22_3 f g l u s))


def c23_6 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(c22_2 f g l u s))


def c23_7 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(c22_3 f g l u s))


def p23 (a E f g l u z s w : ℝ) : ℝ := (c23_0 f g l u s)*(1) + (c23_1 f g l u s)*(w) + (c23_2 f g l u s)*(E) + (c23_3 f g l u s)*(E*w) + (c23_4 f g l u s)*(a) + (c23_5 f g l u s)*(a*w) + (c23_6 f g l u s)*(a*E) + (c23_7 f g l u s)*(a*E*w)


def n24 (a E f g l u z s w : ℝ) : ℝ := (n6 a E f g l u z s w) * (b11 f g l u s)


def c24_0 (f g l u s : ℝ) : ℝ := ((c6_0 f g l u s)*(b11 f g l u s))


def p24 (a E f g l u z s w : ℝ) : ℝ := (c24_0 f g l u s)*(z)


def n25 (a E f g l u z s w : ℝ) : ℝ := (n24 a E f g l u z s w) * (b13 f g l u s)


def c25_0 (f g l u s : ℝ) : ℝ := ((c24_0 f g l u s)*(b13 f g l u s))


def p25 (a E f g l u z s w : ℝ) : ℝ := (c25_0 f g l u s)*(z)


def n26 (a E f g l u z s w : ℝ) : ℝ := (n23 a E f g l u z s w) + (n25 a E f g l u z s w)


def c26_0 (f g l u s : ℝ) : ℝ := (c23_0 f g l u s)


def c26_1 (f g l u s : ℝ) : ℝ := (c23_1 f g l u s)


def c26_2 (f g l u s : ℝ) : ℝ := (c23_2 f g l u s)


def c26_3 (f g l u s : ℝ) : ℝ := (c23_3 f g l u s)


def c26_4 (f g l u s : ℝ) : ℝ := (c25_0 f g l u s)


def c26_5 (f g l u s : ℝ) : ℝ := (c23_4 f g l u s)


def c26_6 (f g l u s : ℝ) : ℝ := (c23_5 f g l u s)


def c26_7 (f g l u s : ℝ) : ℝ := (c23_6 f g l u s)


def c26_8 (f g l u s : ℝ) : ℝ := (c23_7 f g l u s)


def p26 (a E f g l u z s w : ℝ) : ℝ := (c26_0 f g l u s)*(1) + (c26_1 f g l u s)*(w) + (c26_2 f g l u s)*(E) + (c26_3 f g l u s)*(E*w) + (c26_4 f g l u s)*(z) + (c26_5 f g l u s)*(a) + (c26_6 f g l u s)*(a*w) + (c26_7 f g l u s)*(a*E) + (c26_8 f g l u s)*(a*E*w)


def n27 (a E f g l u z s w : ℝ) : ℝ := (b12 f g l u s) * (n26 a E f g l u z s w)


def c27_0 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_0 f g l u s))


def c27_1 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_1 f g l u s))


def c27_2 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_2 f g l u s))


def c27_3 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_3 f g l u s))


def c27_4 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_4 f g l u s))


def c27_5 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_5 f g l u s))


def c27_6 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_6 f g l u s))


def c27_7 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_7 f g l u s))


def c27_8 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c26_8 f g l u s))


def p27 (a E f g l u z s w : ℝ) : ℝ := (c27_0 f g l u s)*(1) + (c27_1 f g l u s)*(w) + (c27_2 f g l u s)*(E) + (c27_3 f g l u s)*(E*w) + (c27_4 f g l u s)*(z) + (c27_5 f g l u s)*(a) + (c27_6 f g l u s)*(a*w) + (c27_7 f g l u s)*(a*E) + (c27_8 f g l u s)*(a*E*w)


def b28 (f g l u s : ℝ) : ℝ := (b5 f g l u s) * (b11 f g l u s)


def b29 (f g l u s : ℝ) : ℝ := (b28 f g l u s) * (b13 f g l u s)


def b30 (f g l u s : ℝ) : ℝ := (-(b29 f g l u s))


def n31 (a E f g l u z s w : ℝ) : ℝ := (n27 a E f g l u z s w) + (b30 f g l u s)


def c31_0 (f g l u s : ℝ) : ℝ := (c27_0 f g l u s) + (b30 f g l u s)


def c31_1 (f g l u s : ℝ) : ℝ := (c27_1 f g l u s)


def c31_2 (f g l u s : ℝ) : ℝ := (c27_2 f g l u s)


def c31_3 (f g l u s : ℝ) : ℝ := (c27_3 f g l u s)


def c31_4 (f g l u s : ℝ) : ℝ := (c27_4 f g l u s)


def c31_5 (f g l u s : ℝ) : ℝ := (c27_5 f g l u s)


def c31_6 (f g l u s : ℝ) : ℝ := (c27_6 f g l u s)


def c31_7 (f g l u s : ℝ) : ℝ := (c27_7 f g l u s)


def c31_8 (f g l u s : ℝ) : ℝ := (c27_8 f g l u s)


def p31 (a E f g l u z s w : ℝ) : ℝ := (c31_0 f g l u s)*(1) + (c31_1 f g l u s)*(w) + (c31_2 f g l u s)*(E) + (c31_3 f g l u s)*(E*w) + (c31_4 f g l u s)*(z) + (c31_5 f g l u s)*(a) + (c31_6 f g l u s)*(a*w) + (c31_7 f g l u s)*(a*E) + (c31_8 f g l u s)*(a*E*w)


def n32 (a E f g l u z s w : ℝ) : ℝ := (b12 f g l u s) * (n10 a E f g l u z s w)


def c32_0 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c10_0 f g l u s))


def c32_1 (f g l u s : ℝ) : ℝ := ((b12 f g l u s)*(c10_1 f g l u s))


def p32 (a E f g l u z s w : ℝ) : ℝ := (c32_0 f g l u s)*(1) + (c32_1 f g l u s)*(E)


def n33 (a E f g l u z s w : ℝ) : ℝ := (n32 a E f g l u z s w) * (n22 a E f g l u z s w)


def c33_0 (f g l u s : ℝ) : ℝ := ((c32_0 f g l u s)*(c22_0 f g l u s))


def c33_1 (f g l u s : ℝ) : ℝ := ((c32_0 f g l u s)*(c22_1 f g l u s))


def c33_2 (f g l u s : ℝ) : ℝ := ((c32_1 f g l u s)*(c22_0 f g l u s))


def c33_3 (f g l u s : ℝ) : ℝ := ((c32_1 f g l u s)*(c22_1 f g l u s))


def c33_4 (f g l u s : ℝ) : ℝ := ((c32_0 f g l u s)*(c22_2 f g l u s))


def c33_5 (f g l u s : ℝ) : ℝ := ((c32_0 f g l u s)*(c22_3 f g l u s))


def c33_6 (f g l u s : ℝ) : ℝ := ((c32_1 f g l u s)*(c22_2 f g l u s))


def c33_7 (f g l u s : ℝ) : ℝ := ((c32_1 f g l u s)*(c22_3 f g l u s))


def p33 (a E f g l u z s w : ℝ) : ℝ := (c33_0 f g l u s)*(1) + (c33_1 f g l u s)*(w) + (c33_2 f g l u s)*(E) + (c33_3 f g l u s)*(E*w) + (c33_4 f g l u s)*(a) + (c33_5 f g l u s)*(a*w) + (c33_6 f g l u s)*(a*E) + (c33_7 f g l u s)*(a*E*w)


def n34 (a E f g l u z s w : ℝ) : ℝ := (n33 a E f g l u z s w) + (n25 a E f g l u z s w)


def c34_0 (f g l u s : ℝ) : ℝ := (c33_0 f g l u s)


def c34_1 (f g l u s : ℝ) : ℝ := (c33_1 f g l u s)


def c34_2 (f g l u s : ℝ) : ℝ := (c33_2 f g l u s)


def c34_3 (f g l u s : ℝ) : ℝ := (c33_3 f g l u s)


def c34_4 (f g l u s : ℝ) : ℝ := (c25_0 f g l u s)


def c34_5 (f g l u s : ℝ) : ℝ := (c33_4 f g l u s)


def c34_6 (f g l u s : ℝ) : ℝ := (c33_5 f g l u s)


def c34_7 (f g l u s : ℝ) : ℝ := (c33_6 f g l u s)


def c34_8 (f g l u s : ℝ) : ℝ := (c33_7 f g l u s)


def p34 (a E f g l u z s w : ℝ) : ℝ := (c34_0 f g l u s)*(1) + (c34_1 f g l u s)*(w) + (c34_2 f g l u s)*(E) + (c34_3 f g l u s)*(E*w) + (c34_4 f g l u s)*(z) + (c34_5 f g l u s)*(a) + (c34_6 f g l u s)*(a*w) + (c34_7 f g l u s)*(a*E) + (c34_8 f g l u s)*(a*E*w)


def n35 (a E f g l u z s w : ℝ) : ℝ := (b2 f g l u s) * (n34 a E f g l u z s w)


def c35_0 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_0 f g l u s))


def c35_1 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_1 f g l u s))


def c35_2 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_2 f g l u s))


def c35_3 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_3 f g l u s))


def c35_4 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_4 f g l u s))


def c35_5 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_5 f g l u s))


def c35_6 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_6 f g l u s))


def c35_7 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_7 f g l u s))


def c35_8 (f g l u s : ℝ) : ℝ := ((b2 f g l u s)*(c34_8 f g l u s))


def p35 (a E f g l u z s w : ℝ) : ℝ := (c35_0 f g l u s)*(1) + (c35_1 f g l u s)*(w) + (c35_2 f g l u s)*(E) + (c35_3 f g l u s)*(E*w) + (c35_4 f g l u s)*(z) + (c35_5 f g l u s)*(a) + (c35_6 f g l u s)*(a*w) + (c35_7 f g l u s)*(a*E) + (c35_8 f g l u s)*(a*E*w)


def n36 (a E f g l u z s w : ℝ) : ℝ := (n27 a E f g l u z s w) + (n35 a E f g l u z s w)


def c36_0 (f g l u s : ℝ) : ℝ := (c27_0 f g l u s) + (c35_0 f g l u s)


def c36_1 (f g l u s : ℝ) : ℝ := (c27_1 f g l u s) + (c35_1 f g l u s)


def c36_2 (f g l u s : ℝ) : ℝ := (c27_2 f g l u s) + (c35_2 f g l u s)


def c36_3 (f g l u s : ℝ) : ℝ := (c27_3 f g l u s) + (c35_3 f g l u s)


def c36_4 (f g l u s : ℝ) : ℝ := (c27_4 f g l u s) + (c35_4 f g l u s)


def c36_5 (f g l u s : ℝ) : ℝ := (c27_5 f g l u s) + (c35_5 f g l u s)


def c36_6 (f g l u s : ℝ) : ℝ := (c27_6 f g l u s) + (c35_6 f g l u s)


def c36_7 (f g l u s : ℝ) : ℝ := (c27_7 f g l u s) + (c35_7 f g l u s)


def c36_8 (f g l u s : ℝ) : ℝ := (c27_8 f g l u s) + (c35_8 f g l u s)


def p36 (a E f g l u z s w : ℝ) : ℝ := (c36_0 f g l u s)*(1) + (c36_1 f g l u s)*(w) + (c36_2 f g l u s)*(E) + (c36_3 f g l u s)*(E*w) + (c36_4 f g l u s)*(z) + (c36_5 f g l u s)*(a) + (c36_6 f g l u s)*(a*w) + (c36_7 f g l u s)*(a*E) + (c36_8 f g l u s)*(a*E*w)


def b37 (f g l u s : ℝ) : ℝ := (b3 f g l u s) * (b5 f g l u s)


def n38 (a E f g l u z s w : ℝ) : ℝ := (b37 f g l u s) * (n22 a E f g l u z s w)


def c38_0 (f g l u s : ℝ) : ℝ := ((b37 f g l u s)*(c22_0 f g l u s))


def c38_1 (f g l u s : ℝ) : ℝ := ((b37 f g l u s)*(c22_1 f g l u s))


def c38_2 (f g l u s : ℝ) : ℝ := ((b37 f g l u s)*(c22_2 f g l u s))


def c38_3 (f g l u s : ℝ) : ℝ := ((b37 f g l u s)*(c22_3 f g l u s))


def p38 (a E f g l u z s w : ℝ) : ℝ := (c38_0 f g l u s)*(1) + (c38_1 f g l u s)*(w) + (c38_2 f g l u s)*(a) + (c38_3 f g l u s)*(a*w)


def n39 (a E f g l u z s w : ℝ) : ℝ := (n36 a E f g l u z s w) + (n38 a E f g l u z s w)


def c39_0 (f g l u s : ℝ) : ℝ := (c36_0 f g l u s) + (c38_0 f g l u s)


def c39_1 (f g l u s : ℝ) : ℝ := (c36_1 f g l u s) + (c38_1 f g l u s)


def c39_2 (f g l u s : ℝ) : ℝ := (c36_2 f g l u s)


def c39_3 (f g l u s : ℝ) : ℝ := (c36_3 f g l u s)


def c39_4 (f g l u s : ℝ) : ℝ := (c36_4 f g l u s)


def c39_5 (f g l u s : ℝ) : ℝ := (c36_5 f g l u s) + (c38_2 f g l u s)


def c39_6 (f g l u s : ℝ) : ℝ := (c36_6 f g l u s) + (c38_3 f g l u s)


def c39_7 (f g l u s : ℝ) : ℝ := (c36_7 f g l u s)


def c39_8 (f g l u s : ℝ) : ℝ := (c36_8 f g l u s)


def p39 (a E f g l u z s w : ℝ) : ℝ := (c39_0 f g l u s)*(1) + (c39_1 f g l u s)*(w) + (c39_2 f g l u s)*(E) + (c39_3 f g l u s)*(E*w) + (c39_4 f g l u s)*(z) + (c39_5 f g l u s)*(a) + (c39_6 f g l u s)*(a*w) + (c39_7 f g l u s)*(a*E) + (c39_8 f g l u s)*(a*E*w)


def n40 (a E f g l u z s w : ℝ) : ℝ := (n10 a E f g l u z s w) * (b2 f g l u s)


def c40_0 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(b2 f g l u s))


def c40_1 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(b2 f g l u s))


def p40 (a E f g l u z s w : ℝ) : ℝ := (c40_0 f g l u s)*(1) + (c40_1 f g l u s)*(E)


def n41 (a E f g l u z s w : ℝ) : ℝ := (n40 a E f g l u z s w) + (b3 f g l u s)


def c41_0 (f g l u s : ℝ) : ℝ := (c40_0 f g l u s) + (b3 f g l u s)


def c41_1 (f g l u s : ℝ) : ℝ := (c40_1 f g l u s)


def p41 (a E f g l u z s w : ℝ) : ℝ := (c41_0 f g l u s)*(1) + (c41_1 f g l u s)*(E)


def n42 (a E f g l u z s w : ℝ) : ℝ := (b4 f g l u s) * (n41 a E f g l u z s w)


def c42_0 (f g l u s : ℝ) : ℝ := ((b4 f g l u s)*(c41_0 f g l u s))


def c42_1 (f g l u s : ℝ) : ℝ := ((b4 f g l u s)*(c41_1 f g l u s))


def p42 (a E f g l u z s w : ℝ) : ℝ := (c42_0 f g l u s)*(1) + (c42_1 f g l u s)*(E)


def n43 (a E f g l u z s w : ℝ) : ℝ := (b9 f g l u s) + (n42 a E f g l u z s w)


def c43_0 (f g l u s : ℝ) : ℝ := (b9 f g l u s) + (c42_0 f g l u s)


def c43_1 (f g l u s : ℝ) : ℝ := (c42_1 f g l u s)


def p43 (a E f g l u z s w : ℝ) : ℝ := (c43_0 f g l u s)*(1) + (c43_1 f g l u s)*(E)


def b44 (f g l u s : ℝ) : ℝ := (-(b9 f g l u s))


def n45 (a E f g l u z s w : ℝ) : ℝ := (n0 a E f g l u z s w) + (b44 f g l u s)


def c45_0 (f g l u s : ℝ) : ℝ := (b44 f g l u s)


def c45_1 (f g l u s : ℝ) : ℝ := (c0_0 f g l u s)


def p45 (a E f g l u z s w : ℝ) : ℝ := (c45_0 f g l u s)*(1) + (c45_1 f g l u s)*(a)


def n46 (a E f g l u z s w : ℝ) : ℝ := (n45 a E f g l u z s w) * (n43 a E f g l u z s w)


def c46_0 (f g l u s : ℝ) : ℝ := ((c45_0 f g l u s)*(c43_0 f g l u s))


def c46_1 (f g l u s : ℝ) : ℝ := ((c45_0 f g l u s)*(c43_1 f g l u s))


def c46_2 (f g l u s : ℝ) : ℝ := ((c45_1 f g l u s)*(c43_0 f g l u s))


def c46_3 (f g l u s : ℝ) : ℝ := ((c45_1 f g l u s)*(c43_1 f g l u s))


def p46 (a E f g l u z s w : ℝ) : ℝ := (c46_0 f g l u s)*(1) + (c46_1 f g l u s)*(E) + (c46_2 f g l u s)*(a) + (c46_3 f g l u s)*(a*E)


def n47 (a E f g l u z s w : ℝ) : ℝ := (n46 a E f g l u z s w) * (b5 f g l u s)


def c47_0 (f g l u s : ℝ) : ℝ := ((c46_0 f g l u s)*(b5 f g l u s))


def c47_1 (f g l u s : ℝ) : ℝ := ((c46_1 f g l u s)*(b5 f g l u s))


def c47_2 (f g l u s : ℝ) : ℝ := ((c46_2 f g l u s)*(b5 f g l u s))


def c47_3 (f g l u s : ℝ) : ℝ := ((c46_3 f g l u s)*(b5 f g l u s))


def p47 (a E f g l u z s w : ℝ) : ℝ := (c47_0 f g l u s)*(1) + (c47_1 f g l u s)*(E) + (c47_2 f g l u s)*(a) + (c47_3 f g l u s)*(a*E)


def n48 (a E f g l u z s w : ℝ) : ℝ := (n47 a E f g l u z s w) * (n17 a E f g l u z s w)


def c48_0 (f g l u s : ℝ) : ℝ := ((c47_0 f g l u s)*(c17_0 f g l u s))


def c48_1 (f g l u s : ℝ) : ℝ := ((c47_0 f g l u s)*(c17_1 f g l u s))


def c48_2 (f g l u s : ℝ) : ℝ := ((c47_1 f g l u s)*(c17_0 f g l u s))


def c48_3 (f g l u s : ℝ) : ℝ := ((c47_1 f g l u s)*(c17_1 f g l u s))


def c48_4 (f g l u s : ℝ) : ℝ := ((c47_2 f g l u s)*(c17_0 f g l u s))


def c48_5 (f g l u s : ℝ) : ℝ := ((c47_2 f g l u s)*(c17_1 f g l u s))


def c48_6 (f g l u s : ℝ) : ℝ := ((c47_3 f g l u s)*(c17_0 f g l u s))


def c48_7 (f g l u s : ℝ) : ℝ := ((c47_3 f g l u s)*(c17_1 f g l u s))


def p48 (a E f g l u z s w : ℝ) : ℝ := (c48_0 f g l u s)*(1) + (c48_1 f g l u s)*(w) + (c48_2 f g l u s)*(E) + (c48_3 f g l u s)*(E*w) + (c48_4 f g l u s)*(a) + (c48_5 f g l u s)*(a*w) + (c48_6 f g l u s)*(a*E) + (c48_7 f g l u s)*(a*E*w)


def n49 (a E f g l u z s w : ℝ) : ℝ := (n48 a E f g l u z s w) * (b12 f g l u s)


def c49_0 (f g l u s : ℝ) : ℝ := ((c48_0 f g l u s)*(b12 f g l u s))


def c49_1 (f g l u s : ℝ) : ℝ := ((c48_1 f g l u s)*(b12 f g l u s))


def c49_2 (f g l u s : ℝ) : ℝ := ((c48_2 f g l u s)*(b12 f g l u s))


def c49_3 (f g l u s : ℝ) : ℝ := ((c48_3 f g l u s)*(b12 f g l u s))


def c49_4 (f g l u s : ℝ) : ℝ := ((c48_4 f g l u s)*(b12 f g l u s))


def c49_5 (f g l u s : ℝ) : ℝ := ((c48_5 f g l u s)*(b12 f g l u s))


def c49_6 (f g l u s : ℝ) : ℝ := ((c48_6 f g l u s)*(b12 f g l u s))


def c49_7 (f g l u s : ℝ) : ℝ := ((c48_7 f g l u s)*(b12 f g l u s))


def p49 (a E f g l u z s w : ℝ) : ℝ := (c49_0 f g l u s)*(1) + (c49_1 f g l u s)*(w) + (c49_2 f g l u s)*(E) + (c49_3 f g l u s)*(E*w) + (c49_4 f g l u s)*(a) + (c49_5 f g l u s)*(a*w) + (c49_6 f g l u s)*(a*E) + (c49_7 f g l u s)*(a*E*w)


def n50 (a E f g l u z s w : ℝ) : ℝ := (n49 a E f g l u z s w) * (b11 f g l u s)


def c50_0 (f g l u s : ℝ) : ℝ := ((c49_0 f g l u s)*(b11 f g l u s))


def c50_1 (f g l u s : ℝ) : ℝ := ((c49_1 f g l u s)*(b11 f g l u s))


def c50_2 (f g l u s : ℝ) : ℝ := ((c49_2 f g l u s)*(b11 f g l u s))


def c50_3 (f g l u s : ℝ) : ℝ := ((c49_3 f g l u s)*(b11 f g l u s))


def c50_4 (f g l u s : ℝ) : ℝ := ((c49_4 f g l u s)*(b11 f g l u s))


def c50_5 (f g l u s : ℝ) : ℝ := ((c49_5 f g l u s)*(b11 f g l u s))


def c50_6 (f g l u s : ℝ) : ℝ := ((c49_6 f g l u s)*(b11 f g l u s))


def c50_7 (f g l u s : ℝ) : ℝ := ((c49_7 f g l u s)*(b11 f g l u s))


def p50 (a E f g l u z s w : ℝ) : ℝ := (c50_0 f g l u s)*(1) + (c50_1 f g l u s)*(w) + (c50_2 f g l u s)*(E) + (c50_3 f g l u s)*(E*w) + (c50_4 f g l u s)*(a) + (c50_5 f g l u s)*(a*w) + (c50_6 f g l u s)*(a*E) + (c50_7 f g l u s)*(a*E*w)


def n51 (a E f g l u z s w : ℝ) : ℝ := (n31 a E f g l u z s w) * (b4 f g l u s)


def c51_0 (f g l u s : ℝ) : ℝ := ((c31_0 f g l u s)*(b4 f g l u s))


def c51_1 (f g l u s : ℝ) : ℝ := ((c31_1 f g l u s)*(b4 f g l u s))


def c51_2 (f g l u s : ℝ) : ℝ := ((c31_2 f g l u s)*(b4 f g l u s))


def c51_3 (f g l u s : ℝ) : ℝ := ((c31_3 f g l u s)*(b4 f g l u s))


def c51_4 (f g l u s : ℝ) : ℝ := ((c31_4 f g l u s)*(b4 f g l u s))


def c51_5 (f g l u s : ℝ) : ℝ := ((c31_5 f g l u s)*(b4 f g l u s))


def c51_6 (f g l u s : ℝ) : ℝ := ((c31_6 f g l u s)*(b4 f g l u s))


def c51_7 (f g l u s : ℝ) : ℝ := ((c31_7 f g l u s)*(b4 f g l u s))


def c51_8 (f g l u s : ℝ) : ℝ := ((c31_8 f g l u s)*(b4 f g l u s))


def p51 (a E f g l u z s w : ℝ) : ℝ := (c51_0 f g l u s)*(1) + (c51_1 f g l u s)*(w) + (c51_2 f g l u s)*(E) + (c51_3 f g l u s)*(E*w) + (c51_4 f g l u s)*(z) + (c51_5 f g l u s)*(a) + (c51_6 f g l u s)*(a*w) + (c51_7 f g l u s)*(a*E) + (c51_8 f g l u s)*(a*E*w)


def n52 (a E f g l u z s w : ℝ) : ℝ := (n51 a E f g l u z s w) * (b2 f g l u s)


def c52_0 (f g l u s : ℝ) : ℝ := ((c51_0 f g l u s)*(b2 f g l u s))


def c52_1 (f g l u s : ℝ) : ℝ := ((c51_1 f g l u s)*(b2 f g l u s))


def c52_2 (f g l u s : ℝ) : ℝ := ((c51_2 f g l u s)*(b2 f g l u s))


def c52_3 (f g l u s : ℝ) : ℝ := ((c51_3 f g l u s)*(b2 f g l u s))


def c52_4 (f g l u s : ℝ) : ℝ := ((c51_4 f g l u s)*(b2 f g l u s))


def c52_5 (f g l u s : ℝ) : ℝ := ((c51_5 f g l u s)*(b2 f g l u s))


def c52_6 (f g l u s : ℝ) : ℝ := ((c51_6 f g l u s)*(b2 f g l u s))


def c52_7 (f g l u s : ℝ) : ℝ := ((c51_7 f g l u s)*(b2 f g l u s))


def c52_8 (f g l u s : ℝ) : ℝ := ((c51_8 f g l u s)*(b2 f g l u s))


def p52 (a E f g l u z s w : ℝ) : ℝ := (c52_0 f g l u s)*(1) + (c52_1 f g l u s)*(w) + (c52_2 f g l u s)*(E) + (c52_3 f g l u s)*(E*w) + (c52_4 f g l u s)*(z) + (c52_5 f g l u s)*(a) + (c52_6 f g l u s)*(a*w) + (c52_7 f g l u s)*(a*E) + (c52_8 f g l u s)*(a*E*w)


def n53 (a E f g l u z s w : ℝ) : ℝ := (n52 a E f g l u z s w) * (b11 f g l u s)


def c53_0 (f g l u s : ℝ) : ℝ := ((c52_0 f g l u s)*(b11 f g l u s))


def c53_1 (f g l u s : ℝ) : ℝ := ((c52_1 f g l u s)*(b11 f g l u s))


def c53_2 (f g l u s : ℝ) : ℝ := ((c52_2 f g l u s)*(b11 f g l u s))


def c53_3 (f g l u s : ℝ) : ℝ := ((c52_3 f g l u s)*(b11 f g l u s))


def c53_4 (f g l u s : ℝ) : ℝ := ((c52_4 f g l u s)*(b11 f g l u s))


def c53_5 (f g l u s : ℝ) : ℝ := ((c52_5 f g l u s)*(b11 f g l u s))


def c53_6 (f g l u s : ℝ) : ℝ := ((c52_6 f g l u s)*(b11 f g l u s))


def c53_7 (f g l u s : ℝ) : ℝ := ((c52_7 f g l u s)*(b11 f g l u s))


def c53_8 (f g l u s : ℝ) : ℝ := ((c52_8 f g l u s)*(b11 f g l u s))


def p53 (a E f g l u z s w : ℝ) : ℝ := (c53_0 f g l u s)*(1) + (c53_1 f g l u s)*(w) + (c53_2 f g l u s)*(E) + (c53_3 f g l u s)*(E*w) + (c53_4 f g l u s)*(z) + (c53_5 f g l u s)*(a) + (c53_6 f g l u s)*(a*w) + (c53_7 f g l u s)*(a*E) + (c53_8 f g l u s)*(a*E*w)


def n54 (a E f g l u z s w : ℝ) : ℝ := (n50 a E f g l u z s w) + (n53 a E f g l u z s w)


def c54_0 (f g l u s : ℝ) : ℝ := (c50_0 f g l u s) + (c53_0 f g l u s)


def c54_1 (f g l u s : ℝ) : ℝ := (c50_1 f g l u s) + (c53_1 f g l u s)


def c54_2 (f g l u s : ℝ) : ℝ := (c50_2 f g l u s) + (c53_2 f g l u s)


def c54_3 (f g l u s : ℝ) : ℝ := (c50_3 f g l u s) + (c53_3 f g l u s)


def c54_4 (f g l u s : ℝ) : ℝ := (c53_4 f g l u s)


def c54_5 (f g l u s : ℝ) : ℝ := (c50_4 f g l u s) + (c53_5 f g l u s)


def c54_6 (f g l u s : ℝ) : ℝ := (c50_5 f g l u s) + (c53_6 f g l u s)


def c54_7 (f g l u s : ℝ) : ℝ := (c50_6 f g l u s) + (c53_7 f g l u s)


def c54_8 (f g l u s : ℝ) : ℝ := (c50_7 f g l u s) + (c53_8 f g l u s)


def p54 (a E f g l u z s w : ℝ) : ℝ := (c54_0 f g l u s)*(1) + (c54_1 f g l u s)*(w) + (c54_2 f g l u s)*(E) + (c54_3 f g l u s)*(E*w) + (c54_4 f g l u s)*(z) + (c54_5 f g l u s)*(a) + (c54_6 f g l u s)*(a*w) + (c54_7 f g l u s)*(a*E) + (c54_8 f g l u s)*(a*E*w)


def n55 (a E f g l u z s w : ℝ) : ℝ := (n31 a E f g l u z s w) * (n17 a E f g l u z s w)


def c55_0 (f g l u s : ℝ) : ℝ := ((c31_0 f g l u s)*(c17_0 f g l u s))


def c55_1 (f g l u s : ℝ) : ℝ := ((c31_0 f g l u s)*(c17_1 f g l u s)) + ((c31_1 f g l u s)*(c17_0 f g l u s))


def c55_2 (f g l u s : ℝ) : ℝ := ((c31_1 f g l u s)*(c17_1 f g l u s))


def c55_3 (f g l u s : ℝ) : ℝ := ((c31_2 f g l u s)*(c17_0 f g l u s))


def c55_4 (f g l u s : ℝ) : ℝ := ((c31_2 f g l u s)*(c17_1 f g l u s)) + ((c31_3 f g l u s)*(c17_0 f g l u s))


def c55_5 (f g l u s : ℝ) : ℝ := ((c31_3 f g l u s)*(c17_1 f g l u s))


def c55_6 (f g l u s : ℝ) : ℝ := ((c31_4 f g l u s)*(c17_0 f g l u s))


def c55_7 (f g l u s : ℝ) : ℝ := ((c31_4 f g l u s)*(c17_1 f g l u s))


def c55_8 (f g l u s : ℝ) : ℝ := ((c31_5 f g l u s)*(c17_0 f g l u s))


def c55_9 (f g l u s : ℝ) : ℝ := ((c31_5 f g l u s)*(c17_1 f g l u s)) + ((c31_6 f g l u s)*(c17_0 f g l u s))


def c55_10 (f g l u s : ℝ) : ℝ := ((c31_6 f g l u s)*(c17_1 f g l u s))


def c55_11 (f g l u s : ℝ) : ℝ := ((c31_7 f g l u s)*(c17_0 f g l u s))


def c55_12 (f g l u s : ℝ) : ℝ := ((c31_7 f g l u s)*(c17_1 f g l u s)) + ((c31_8 f g l u s)*(c17_0 f g l u s))


def c55_13 (f g l u s : ℝ) : ℝ := ((c31_8 f g l u s)*(c17_1 f g l u s))


def p55 (a E f g l u z s w : ℝ) : ℝ := (c55_0 f g l u s)*(1) + (c55_1 f g l u s)*(w) + (c55_2 f g l u s)*(w^2) + (c55_3 f g l u s)*(E) + (c55_4 f g l u s)*(E*w) + (c55_5 f g l u s)*(E*w^2) + (c55_6 f g l u s)*(z) + (c55_7 f g l u s)*(z*w) + (c55_8 f g l u s)*(a) + (c55_9 f g l u s)*(a*w) + (c55_10 f g l u s)*(a*w^2) + (c55_11 f g l u s)*(a*E) + (c55_12 f g l u s)*(a*E*w) + (c55_13 f g l u s)*(a*E*w^2)


def n56 (a E f g l u z s w : ℝ) : ℝ := (n55 a E f g l u z s w) * (b12 f g l u s)


def c56_0 (f g l u s : ℝ) : ℝ := ((c55_0 f g l u s)*(b12 f g l u s))


def c56_1 (f g l u s : ℝ) : ℝ := ((c55_1 f g l u s)*(b12 f g l u s))


def c56_2 (f g l u s : ℝ) : ℝ := ((c55_2 f g l u s)*(b12 f g l u s))


def c56_3 (f g l u s : ℝ) : ℝ := ((c55_3 f g l u s)*(b12 f g l u s))


def c56_4 (f g l u s : ℝ) : ℝ := ((c55_4 f g l u s)*(b12 f g l u s))


def c56_5 (f g l u s : ℝ) : ℝ := ((c55_5 f g l u s)*(b12 f g l u s))


def c56_6 (f g l u s : ℝ) : ℝ := ((c55_6 f g l u s)*(b12 f g l u s))


def c56_7 (f g l u s : ℝ) : ℝ := ((c55_7 f g l u s)*(b12 f g l u s))


def c56_8 (f g l u s : ℝ) : ℝ := ((c55_8 f g l u s)*(b12 f g l u s))


def c56_9 (f g l u s : ℝ) : ℝ := ((c55_9 f g l u s)*(b12 f g l u s))


def c56_10 (f g l u s : ℝ) : ℝ := ((c55_10 f g l u s)*(b12 f g l u s))


def c56_11 (f g l u s : ℝ) : ℝ := ((c55_11 f g l u s)*(b12 f g l u s))


def c56_12 (f g l u s : ℝ) : ℝ := ((c55_12 f g l u s)*(b12 f g l u s))


def c56_13 (f g l u s : ℝ) : ℝ := ((c55_13 f g l u s)*(b12 f g l u s))


def p56 (a E f g l u z s w : ℝ) : ℝ := (c56_0 f g l u s)*(1) + (c56_1 f g l u s)*(w) + (c56_2 f g l u s)*(w^2) + (c56_3 f g l u s)*(E) + (c56_4 f g l u s)*(E*w) + (c56_5 f g l u s)*(E*w^2) + (c56_6 f g l u s)*(z) + (c56_7 f g l u s)*(z*w) + (c56_8 f g l u s)*(a) + (c56_9 f g l u s)*(a*w) + (c56_10 f g l u s)*(a*w^2) + (c56_11 f g l u s)*(a*E) + (c56_12 f g l u s)*(a*E*w) + (c56_13 f g l u s)*(a*E*w^2)


def n57 (a E f g l u z s w : ℝ) : ℝ := (-(n56 a E f g l u z s w))


def c57_0 (f g l u s : ℝ) : ℝ := (-(c56_0 f g l u s))


def c57_1 (f g l u s : ℝ) : ℝ := (-(c56_1 f g l u s))


def c57_2 (f g l u s : ℝ) : ℝ := (-(c56_2 f g l u s))


def c57_3 (f g l u s : ℝ) : ℝ := (-(c56_3 f g l u s))


def c57_4 (f g l u s : ℝ) : ℝ := (-(c56_4 f g l u s))


def c57_5 (f g l u s : ℝ) : ℝ := (-(c56_5 f g l u s))


def c57_6 (f g l u s : ℝ) : ℝ := (-(c56_6 f g l u s))


def c57_7 (f g l u s : ℝ) : ℝ := (-(c56_7 f g l u s))


def c57_8 (f g l u s : ℝ) : ℝ := (-(c56_8 f g l u s))


def c57_9 (f g l u s : ℝ) : ℝ := (-(c56_9 f g l u s))


def c57_10 (f g l u s : ℝ) : ℝ := (-(c56_10 f g l u s))


def c57_11 (f g l u s : ℝ) : ℝ := (-(c56_11 f g l u s))


def c57_12 (f g l u s : ℝ) : ℝ := (-(c56_12 f g l u s))


def c57_13 (f g l u s : ℝ) : ℝ := (-(c56_13 f g l u s))


def p57 (a E f g l u z s w : ℝ) : ℝ := (c57_0 f g l u s)*(1) + (c57_1 f g l u s)*(w) + (c57_2 f g l u s)*(w^2) + (c57_3 f g l u s)*(E) + (c57_4 f g l u s)*(E*w) + (c57_5 f g l u s)*(E*w^2) + (c57_6 f g l u s)*(z) + (c57_7 f g l u s)*(z*w) + (c57_8 f g l u s)*(a) + (c57_9 f g l u s)*(a*w) + (c57_10 f g l u s)*(a*w^2) + (c57_11 f g l u s)*(a*E) + (c57_12 f g l u s)*(a*E*w) + (c57_13 f g l u s)*(a*E*w^2)


def n58 (a E f g l u z s w : ℝ) : ℝ := (n54 a E f g l u z s w) + (n57 a E f g l u z s w)


def c58_0 (f g l u s : ℝ) : ℝ := (c54_0 f g l u s) + (c57_0 f g l u s)


def c58_1 (f g l u s : ℝ) : ℝ := (c54_1 f g l u s) + (c57_1 f g l u s)


def c58_2 (f g l u s : ℝ) : ℝ := (c57_2 f g l u s)


def c58_3 (f g l u s : ℝ) : ℝ := (c54_2 f g l u s) + (c57_3 f g l u s)


def c58_4 (f g l u s : ℝ) : ℝ := (c54_3 f g l u s) + (c57_4 f g l u s)


def c58_5 (f g l u s : ℝ) : ℝ := (c57_5 f g l u s)


def c58_6 (f g l u s : ℝ) : ℝ := (c54_4 f g l u s) + (c57_6 f g l u s)


def c58_7 (f g l u s : ℝ) : ℝ := (c57_7 f g l u s)


def c58_8 (f g l u s : ℝ) : ℝ := (c54_5 f g l u s) + (c57_8 f g l u s)


def c58_9 (f g l u s : ℝ) : ℝ := (c54_6 f g l u s) + (c57_9 f g l u s)


def c58_10 (f g l u s : ℝ) : ℝ := (c57_10 f g l u s)


def c58_11 (f g l u s : ℝ) : ℝ := (c54_7 f g l u s) + (c57_11 f g l u s)


def c58_12 (f g l u s : ℝ) : ℝ := (c54_8 f g l u s) + (c57_12 f g l u s)


def c58_13 (f g l u s : ℝ) : ℝ := (c57_13 f g l u s)


def p58 (a E f g l u z s w : ℝ) : ℝ := (c58_0 f g l u s)*(1) + (c58_1 f g l u s)*(w) + (c58_2 f g l u s)*(w^2) + (c58_3 f g l u s)*(E) + (c58_4 f g l u s)*(E*w) + (c58_5 f g l u s)*(E*w^2) + (c58_6 f g l u s)*(z) + (c58_7 f g l u s)*(z*w) + (c58_8 f g l u s)*(a) + (c58_9 f g l u s)*(a*w) + (c58_10 f g l u s)*(a*w^2) + (c58_11 f g l u s)*(a*E) + (c58_12 f g l u s)*(a*E*w) + (c58_13 f g l u s)*(a*E*w^2)


def b59 (f g l u s : ℝ) : ℝ := (b9 f g l u s) + (b14 f g l u s)


def b60 (f g l u s : ℝ) : ℝ := (b11 f g l u s) * (b59 f g l u s)


def n61 (a E f g l u z s w : ℝ) : ℝ := (n10 a E f g l u z s w) * (n17 a E f g l u z s w)


def c61_0 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(c17_0 f g l u s))


def c61_1 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(c17_1 f g l u s))


def c61_2 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(c17_0 f g l u s))


def c61_3 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(c17_1 f g l u s))


def p61 (a E f g l u z s w : ℝ) : ℝ := (c61_0 f g l u s)*(1) + (c61_1 f g l u s)*(w) + (c61_2 f g l u s)*(E) + (c61_3 f g l u s)*(E*w)


def n62 (a E f g l u z s w : ℝ) : ℝ := (n61 a E f g l u z s w) * (b12 f g l u s)


def c62_0 (f g l u s : ℝ) : ℝ := ((c61_0 f g l u s)*(b12 f g l u s))


def c62_1 (f g l u s : ℝ) : ℝ := ((c61_1 f g l u s)*(b12 f g l u s))


def c62_2 (f g l u s : ℝ) : ℝ := ((c61_2 f g l u s)*(b12 f g l u s))


def c62_3 (f g l u s : ℝ) : ℝ := ((c61_3 f g l u s)*(b12 f g l u s))


def p62 (a E f g l u z s w : ℝ) : ℝ := (c62_0 f g l u s)*(1) + (c62_1 f g l u s)*(w) + (c62_2 f g l u s)*(E) + (c62_3 f g l u s)*(E*w)


def n63 (a E f g l u z s w : ℝ) : ℝ := (b60 f g l u s) + (n62 a E f g l u z s w)


def c63_0 (f g l u s : ℝ) : ℝ := (b60 f g l u s) + (c62_0 f g l u s)


def c63_1 (f g l u s : ℝ) : ℝ := (c62_1 f g l u s)


def c63_2 (f g l u s : ℝ) : ℝ := (c62_2 f g l u s)


def c63_3 (f g l u s : ℝ) : ℝ := (c62_3 f g l u s)


def p63 (a E f g l u z s w : ℝ) : ℝ := (c63_0 f g l u s)*(1) + (c63_1 f g l u s)*(w) + (c63_2 f g l u s)*(E) + (c63_3 f g l u s)*(E*w)


def b64 (f g l u s : ℝ) : ℝ := (b2 f g l u s) * (b11 f g l u s)


def n65 (a E f g l u z s w : ℝ) : ℝ := (n41 a E f g l u z s w) * (n17 a E f g l u z s w)


def c65_0 (f g l u s : ℝ) : ℝ := ((c41_0 f g l u s)*(c17_0 f g l u s))


def c65_1 (f g l u s : ℝ) : ℝ := ((c41_0 f g l u s)*(c17_1 f g l u s))


def c65_2 (f g l u s : ℝ) : ℝ := ((c41_1 f g l u s)*(c17_0 f g l u s))


def c65_3 (f g l u s : ℝ) : ℝ := ((c41_1 f g l u s)*(c17_1 f g l u s))


def p65 (a E f g l u z s w : ℝ) : ℝ := (c65_0 f g l u s)*(1) + (c65_1 f g l u s)*(w) + (c65_2 f g l u s)*(E) + (c65_3 f g l u s)*(E*w)


def n66 (a E f g l u z s w : ℝ) : ℝ := (n65 a E f g l u z s w) * (b12 f g l u s)


def c66_0 (f g l u s : ℝ) : ℝ := ((c65_0 f g l u s)*(b12 f g l u s))


def c66_1 (f g l u s : ℝ) : ℝ := ((c65_1 f g l u s)*(b12 f g l u s))


def c66_2 (f g l u s : ℝ) : ℝ := ((c65_2 f g l u s)*(b12 f g l u s))


def c66_3 (f g l u s : ℝ) : ℝ := ((c65_3 f g l u s)*(b12 f g l u s))


def p66 (a E f g l u z s w : ℝ) : ℝ := (c66_0 f g l u s)*(1) + (c66_1 f g l u s)*(w) + (c66_2 f g l u s)*(E) + (c66_3 f g l u s)*(E*w)


def n67 (a E f g l u z s w : ℝ) : ℝ := (b64 f g l u s) + (n66 a E f g l u z s w)


def c67_0 (f g l u s : ℝ) : ℝ := (b64 f g l u s) + (c66_0 f g l u s)


def c67_1 (f g l u s : ℝ) : ℝ := (c66_1 f g l u s)


def c67_2 (f g l u s : ℝ) : ℝ := (c66_2 f g l u s)


def c67_3 (f g l u s : ℝ) : ℝ := (c66_3 f g l u s)


def p67 (a E f g l u z s w : ℝ) : ℝ := (c67_0 f g l u s)*(1) + (c67_1 f g l u s)*(w) + (c67_2 f g l u s)*(E) + (c67_3 f g l u s)*(E*w)


def n68 (a E f g l u z s w : ℝ) : ℝ := (n10 a E f g l u z s w) * (b5 f g l u s)


def c68_0 (f g l u s : ℝ) : ℝ := ((c10_0 f g l u s)*(b5 f g l u s))


def c68_1 (f g l u s : ℝ) : ℝ := ((c10_1 f g l u s)*(b5 f g l u s))


def p68 (a E f g l u z s w : ℝ) : ℝ := (c68_0 f g l u s)*(1) + (c68_1 f g l u s)*(E)


def n69 (a E f g l u z s w : ℝ) : ℝ := (n68 a E f g l u z s w) * (n17 a E f g l u z s w)


def c69_0 (f g l u s : ℝ) : ℝ := ((c68_0 f g l u s)*(c17_0 f g l u s))


def c69_1 (f g l u s : ℝ) : ℝ := ((c68_0 f g l u s)*(c17_1 f g l u s))


def c69_2 (f g l u s : ℝ) : ℝ := ((c68_1 f g l u s)*(c17_0 f g l u s))


def c69_3 (f g l u s : ℝ) : ℝ := ((c68_1 f g l u s)*(c17_1 f g l u s))


def p69 (a E f g l u z s w : ℝ) : ℝ := (c69_0 f g l u s)*(1) + (c69_1 f g l u s)*(w) + (c69_2 f g l u s)*(E) + (c69_3 f g l u s)*(E*w)


def n70 (a E f g l u z s w : ℝ) : ℝ := (n69 a E f g l u z s w) + (n31 a E f g l u z s w)


def c70_0 (f g l u s : ℝ) : ℝ := (c69_0 f g l u s) + (c31_0 f g l u s)


def c70_1 (f g l u s : ℝ) : ℝ := (c69_1 f g l u s) + (c31_1 f g l u s)


def c70_2 (f g l u s : ℝ) : ℝ := (c69_2 f g l u s) + (c31_2 f g l u s)


def c70_3 (f g l u s : ℝ) : ℝ := (c69_3 f g l u s) + (c31_3 f g l u s)


def c70_4 (f g l u s : ℝ) : ℝ := (c31_4 f g l u s)


def c70_5 (f g l u s : ℝ) : ℝ := (c31_5 f g l u s)


def c70_6 (f g l u s : ℝ) : ℝ := (c31_6 f g l u s)


def c70_7 (f g l u s : ℝ) : ℝ := (c31_7 f g l u s)


def c70_8 (f g l u s : ℝ) : ℝ := (c31_8 f g l u s)


def p70 (a E f g l u z s w : ℝ) : ℝ := (c70_0 f g l u s)*(1) + (c70_1 f g l u s)*(w) + (c70_2 f g l u s)*(E) + (c70_3 f g l u s)*(E*w) + (c70_4 f g l u s)*(z) + (c70_5 f g l u s)*(a) + (c70_6 f g l u s)*(a*w) + (c70_7 f g l u s)*(a*E) + (c70_8 f g l u s)*(a*E*w)


def n71 (a E f g l u z s w : ℝ) : ℝ := (n70 a E f g l u z s w) * (n39 a E f g l u z s w)


def c71_0 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_0 f g l u s))


def c71_1 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_1 f g l u s)) + ((c70_1 f g l u s)*(c39_0 f g l u s))


def c71_2 (f g l u s : ℝ) : ℝ := ((c70_1 f g l u s)*(c39_1 f g l u s))


def c71_3 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_2 f g l u s)) + ((c70_2 f g l u s)*(c39_0 f g l u s))


def c71_4 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_3 f g l u s)) + ((c70_1 f g l u s)*(c39_2 f g l u s)) + ((c70_2 f g l u s)*(c39_1 f g l u s)) + ((c70_3 f g l u s)*(c39_0 f g l u s))


def c71_5 (f g l u s : ℝ) : ℝ := ((c70_1 f g l u s)*(c39_3 f g l u s)) + ((c70_3 f g l u s)*(c39_1 f g l u s))


def c71_6 (f g l u s : ℝ) : ℝ := ((c70_2 f g l u s)*(c39_2 f g l u s))


def c71_7 (f g l u s : ℝ) : ℝ := ((c70_2 f g l u s)*(c39_3 f g l u s)) + ((c70_3 f g l u s)*(c39_2 f g l u s))


def c71_8 (f g l u s : ℝ) : ℝ := ((c70_3 f g l u s)*(c39_3 f g l u s))


def c71_9 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_0 f g l u s))


def c71_10 (f g l u s : ℝ) : ℝ := ((c70_1 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_1 f g l u s))


def c71_11 (f g l u s : ℝ) : ℝ := ((c70_2 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_2 f g l u s))


def c71_12 (f g l u s : ℝ) : ℝ := ((c70_3 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_3 f g l u s))


def c71_13 (f g l u s : ℝ) : ℝ := ((c70_4 f g l u s)*(c39_4 f g l u s))


def c71_14 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_5 f g l u s)) + ((c70_5 f g l u s)*(c39_0 f g l u s))


def c71_15 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_6 f g l u s)) + ((c70_1 f g l u s)*(c39_5 f g l u s)) + ((c70_5 f g l u s)*(c39_1 f g l u s)) + ((c70_6 f g l u s)*(c39_0 f g l u s))


def c71_16 (f g l u s : ℝ) : ℝ := ((c70_1 f g l u s)*(c39_6 f g l u s)) + ((c70_6 f g l u s)*(c39_1 f g l u s))


def c71_17 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_7 f g l u s)) + ((c70_2 f g l u s)*(c39_5 f g l u s)) + ((c70_5 f g l u s)*(c39_2 f g l u s)) + ((c70_7 f g l u s)*(c39_0 f g l u s))


def c71_18 (f g l u s : ℝ) : ℝ := ((c70_0 f g l u s)*(c39_8 f g l u s)) + ((c70_1 f g l u s)*(c39_7 f g l u s)) + ((c70_2 f g l u s)*(c39_6 f g l u s)) + ((c70_3 f g l u s)*(c39_5 f g l u s)) + ((c70_5 f g l u s)*(c39_3 f g l u s)) + ((c70_6 f g l u s)*(c39_2 f g l u s)) + ((c70_7 f g l u s)*(c39_1 f g l u s)) + ((c70_8 f g l u s)*(c39_0 f g l u s))


def c71_19 (f g l u s : ℝ) : ℝ := ((c70_1 f g l u s)*(c39_8 f g l u s)) + ((c70_3 f g l u s)*(c39_6 f g l u s)) + ((c70_6 f g l u s)*(c39_3 f g l u s)) + ((c70_8 f g l u s)*(c39_1 f g l u s))


def c71_20 (f g l u s : ℝ) : ℝ := ((c70_2 f g l u s)*(c39_7 f g l u s)) + ((c70_7 f g l u s)*(c39_2 f g l u s))


def c71_21 (f g l u s : ℝ) : ℝ := ((c70_2 f g l u s)*(c39_8 f g l u s)) + ((c70_3 f g l u s)*(c39_7 f g l u s)) + ((c70_7 f g l u s)*(c39_3 f g l u s)) + ((c70_8 f g l u s)*(c39_2 f g l u s))


def c71_22 (f g l u s : ℝ) : ℝ := ((c70_3 f g l u s)*(c39_8 f g l u s)) + ((c70_8 f g l u s)*(c39_3 f g l u s))


def c71_23 (f g l u s : ℝ) : ℝ := ((c70_5 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_5 f g l u s))


def c71_24 (f g l u s : ℝ) : ℝ := ((c70_6 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_6 f g l u s))


def c71_25 (f g l u s : ℝ) : ℝ := ((c70_7 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_7 f g l u s))


def c71_26 (f g l u s : ℝ) : ℝ := ((c70_8 f g l u s)*(c39_4 f g l u s)) + ((c70_4 f g l u s)*(c39_8 f g l u s))


def c71_27 (f g l u s : ℝ) : ℝ := ((c70_5 f g l u s)*(c39_5 f g l u s))


def c71_28 (f g l u s : ℝ) : ℝ := ((c70_5 f g l u s)*(c39_6 f g l u s)) + ((c70_6 f g l u s)*(c39_5 f g l u s))


def c71_29 (f g l u s : ℝ) : ℝ := ((c70_6 f g l u s)*(c39_6 f g l u s))


def c71_30 (f g l u s : ℝ) : ℝ := ((c70_5 f g l u s)*(c39_7 f g l u s)) + ((c70_7 f g l u s)*(c39_5 f g l u s))


def c71_31 (f g l u s : ℝ) : ℝ := ((c70_5 f g l u s)*(c39_8 f g l u s)) + ((c70_6 f g l u s)*(c39_7 f g l u s)) + ((c70_7 f g l u s)*(c39_6 f g l u s)) + ((c70_8 f g l u s)*(c39_5 f g l u s))


def c71_32 (f g l u s : ℝ) : ℝ := ((c70_6 f g l u s)*(c39_8 f g l u s)) + ((c70_8 f g l u s)*(c39_6 f g l u s))


def c71_33 (f g l u s : ℝ) : ℝ := ((c70_7 f g l u s)*(c39_7 f g l u s))


def c71_34 (f g l u s : ℝ) : ℝ := ((c70_7 f g l u s)*(c39_8 f g l u s)) + ((c70_8 f g l u s)*(c39_7 f g l u s))


def c71_35 (f g l u s : ℝ) : ℝ := ((c70_8 f g l u s)*(c39_8 f g l u s))


def p71 (a E f g l u z s w : ℝ) : ℝ := (c71_0 f g l u s)*(1) + (c71_1 f g l u s)*(w) + (c71_2 f g l u s)*(w^2) + (c71_3 f g l u s)*(E) + (c71_4 f g l u s)*(E*w) + (c71_5 f g l u s)*(E*w^2) + (c71_6 f g l u s)*(E^2) + (c71_7 f g l u s)*(E^2*w) + (c71_8 f g l u s)*(E^2*w^2) + (c71_9 f g l u s)*(z) + (c71_10 f g l u s)*(z*w) + (c71_11 f g l u s)*(z*E) + (c71_12 f g l u s)*(z*E*w) + (c71_13 f g l u s)*(z^2) + (c71_14 f g l u s)*(a) + (c71_15 f g l u s)*(a*w) + (c71_16 f g l u s)*(a*w^2) + (c71_17 f g l u s)*(a*E) + (c71_18 f g l u s)*(a*E*w) + (c71_19 f g l u s)*(a*E*w^2) + (c71_20 f g l u s)*(a*E^2) + (c71_21 f g l u s)*(a*E^2*w) + (c71_22 f g l u s)*(a*E^2*w^2) + (c71_23 f g l u s)*(a*z) + (c71_24 f g l u s)*(a*z*w) + (c71_25 f g l u s)*(a*z*E) + (c71_26 f g l u s)*(a*z*E*w) + (c71_27 f g l u s)*(a^2) + (c71_28 f g l u s)*(a^2*w) + (c71_29 f g l u s)*(a^2*w^2) + (c71_30 f g l u s)*(a^2*E) + (c71_31 f g l u s)*(a^2*E*w) + (c71_32 f g l u s)*(a^2*E*w^2) + (c71_33 f g l u s)*(a^2*E^2) + (c71_34 f g l u s)*(a^2*E^2*w) + (c71_35 f g l u s)*(a^2*E^2*w^2)


def n72 (a E f g l u z s w : ℝ) : ℝ := (n63 a E f g l u z s w) + (n67 a E f g l u z s w)


def c72_0 (f g l u s : ℝ) : ℝ := (c63_0 f g l u s) + (c67_0 f g l u s)


def c72_1 (f g l u s : ℝ) : ℝ := (c63_1 f g l u s) + (c67_1 f g l u s)


def c72_2 (f g l u s : ℝ) : ℝ := (c63_2 f g l u s) + (c67_2 f g l u s)


def c72_3 (f g l u s : ℝ) : ℝ := (c63_3 f g l u s) + (c67_3 f g l u s)


def p72 (a E f g l u z s w : ℝ) : ℝ := (c72_0 f g l u s)*(1) + (c72_1 f g l u s)*(w) + (c72_2 f g l u s)*(E) + (c72_3 f g l u s)*(E*w)


def n73 (a E f g l u z s w : ℝ) : ℝ := (n71 a E f g l u z s w) * (n72 a E f g l u z s w)


def c73_0 (f g l u s : ℝ) : ℝ := ((c71_0 f g l u s)*(c72_0 f g l u s))


def c73_1 (f g l u s : ℝ) : ℝ := ((c71_0 f g l u s)*(c72_1 f g l u s)) + ((c71_1 f g l u s)*(c72_0 f g l u s))


def c73_2 (f g l u s : ℝ) : ℝ := ((c71_1 f g l u s)*(c72_1 f g l u s)) + ((c71_2 f g l u s)*(c72_0 f g l u s))


def c73_3 (f g l u s : ℝ) : ℝ := ((c71_2 f g l u s)*(c72_1 f g l u s))


def c73_4 (f g l u s : ℝ) : ℝ := ((c71_0 f g l u s)*(c72_2 f g l u s)) + ((c71_3 f g l u s)*(c72_0 f g l u s))


def c73_5 (f g l u s : ℝ) : ℝ := ((c71_0 f g l u s)*(c72_3 f g l u s)) + ((c71_1 f g l u s)*(c72_2 f g l u s)) + ((c71_3 f g l u s)*(c72_1 f g l u s)) + ((c71_4 f g l u s)*(c72_0 f g l u s))


def c73_6 (f g l u s : ℝ) : ℝ := ((c71_1 f g l u s)*(c72_3 f g l u s)) + ((c71_4 f g l u s)*(c72_1 f g l u s)) + ((c71_2 f g l u s)*(c72_2 f g l u s)) + ((c71_5 f g l u s)*(c72_0 f g l u s))


def c73_7 (f g l u s : ℝ) : ℝ := ((c71_2 f g l u s)*(c72_3 f g l u s)) + ((c71_5 f g l u s)*(c72_1 f g l u s))


def c73_8 (f g l u s : ℝ) : ℝ := ((c71_3 f g l u s)*(c72_2 f g l u s)) + ((c71_6 f g l u s)*(c72_0 f g l u s))


def c73_9 (f g l u s : ℝ) : ℝ := ((c71_3 f g l u s)*(c72_3 f g l u s)) + ((c71_4 f g l u s)*(c72_2 f g l u s)) + ((c71_6 f g l u s)*(c72_1 f g l u s)) + ((c71_7 f g l u s)*(c72_0 f g l u s))


def c73_10 (f g l u s : ℝ) : ℝ := ((c71_4 f g l u s)*(c72_3 f g l u s)) + ((c71_5 f g l u s)*(c72_2 f g l u s)) + ((c71_7 f g l u s)*(c72_1 f g l u s)) + ((c71_8 f g l u s)*(c72_0 f g l u s))


def c73_11 (f g l u s : ℝ) : ℝ := ((c71_5 f g l u s)*(c72_3 f g l u s)) + ((c71_8 f g l u s)*(c72_1 f g l u s))


def c73_12 (f g l u s : ℝ) : ℝ := ((c71_6 f g l u s)*(c72_2 f g l u s))


def c73_13 (f g l u s : ℝ) : ℝ := ((c71_6 f g l u s)*(c72_3 f g l u s)) + ((c71_7 f g l u s)*(c72_2 f g l u s))


def c73_14 (f g l u s : ℝ) : ℝ := ((c71_7 f g l u s)*(c72_3 f g l u s)) + ((c71_8 f g l u s)*(c72_2 f g l u s))


def c73_15 (f g l u s : ℝ) : ℝ := ((c71_8 f g l u s)*(c72_3 f g l u s))


def c73_16 (f g l u s : ℝ) : ℝ := ((c71_9 f g l u s)*(c72_0 f g l u s))


def c73_17 (f g l u s : ℝ) : ℝ := ((c71_9 f g l u s)*(c72_1 f g l u s)) + ((c71_10 f g l u s)*(c72_0 f g l u s))


def c73_18 (f g l u s : ℝ) : ℝ := ((c71_10 f g l u s)*(c72_1 f g l u s))


def c73_19 (f g l u s : ℝ) : ℝ := ((c71_9 f g l u s)*(c72_2 f g l u s)) + ((c71_11 f g l u s)*(c72_0 f g l u s))


def c73_20 (f g l u s : ℝ) : ℝ := ((c71_9 f g l u s)*(c72_3 f g l u s)) + ((c71_10 f g l u s)*(c72_2 f g l u s)) + ((c71_11 f g l u s)*(c72_1 f g l u s)) + ((c71_12 f g l u s)*(c72_0 f g l u s))


def c73_21 (f g l u s : ℝ) : ℝ := ((c71_10 f g l u s)*(c72_3 f g l u s)) + ((c71_12 f g l u s)*(c72_1 f g l u s))


def c73_22 (f g l u s : ℝ) : ℝ := ((c71_11 f g l u s)*(c72_2 f g l u s))


def c73_23 (f g l u s : ℝ) : ℝ := ((c71_11 f g l u s)*(c72_3 f g l u s)) + ((c71_12 f g l u s)*(c72_2 f g l u s))


def c73_24 (f g l u s : ℝ) : ℝ := ((c71_12 f g l u s)*(c72_3 f g l u s))


def c73_25 (f g l u s : ℝ) : ℝ := ((c71_13 f g l u s)*(c72_0 f g l u s))


def c73_26 (f g l u s : ℝ) : ℝ := ((c71_13 f g l u s)*(c72_1 f g l u s))


def c73_27 (f g l u s : ℝ) : ℝ := ((c71_13 f g l u s)*(c72_2 f g l u s))


def c73_28 (f g l u s : ℝ) : ℝ := ((c71_13 f g l u s)*(c72_3 f g l u s))


def c73_29 (f g l u s : ℝ) : ℝ := ((c71_14 f g l u s)*(c72_0 f g l u s))


def c73_30 (f g l u s : ℝ) : ℝ := ((c71_14 f g l u s)*(c72_1 f g l u s)) + ((c71_15 f g l u s)*(c72_0 f g l u s))


def c73_31 (f g l u s : ℝ) : ℝ := ((c71_15 f g l u s)*(c72_1 f g l u s)) + ((c71_16 f g l u s)*(c72_0 f g l u s))


def c73_32 (f g l u s : ℝ) : ℝ := ((c71_16 f g l u s)*(c72_1 f g l u s))


def c73_33 (f g l u s : ℝ) : ℝ := ((c71_14 f g l u s)*(c72_2 f g l u s)) + ((c71_17 f g l u s)*(c72_0 f g l u s))


def c73_34 (f g l u s : ℝ) : ℝ := ((c71_14 f g l u s)*(c72_3 f g l u s)) + ((c71_15 f g l u s)*(c72_2 f g l u s)) + ((c71_17 f g l u s)*(c72_1 f g l u s)) + ((c71_18 f g l u s)*(c72_0 f g l u s))


def c73_35 (f g l u s : ℝ) : ℝ := ((c71_15 f g l u s)*(c72_3 f g l u s)) + ((c71_18 f g l u s)*(c72_1 f g l u s)) + ((c71_16 f g l u s)*(c72_2 f g l u s)) + ((c71_19 f g l u s)*(c72_0 f g l u s))


def c73_36 (f g l u s : ℝ) : ℝ := ((c71_16 f g l u s)*(c72_3 f g l u s)) + ((c71_19 f g l u s)*(c72_1 f g l u s))


def c73_37 (f g l u s : ℝ) : ℝ := ((c71_17 f g l u s)*(c72_2 f g l u s)) + ((c71_20 f g l u s)*(c72_0 f g l u s))


def c73_38 (f g l u s : ℝ) : ℝ := ((c71_17 f g l u s)*(c72_3 f g l u s)) + ((c71_18 f g l u s)*(c72_2 f g l u s)) + ((c71_20 f g l u s)*(c72_1 f g l u s)) + ((c71_21 f g l u s)*(c72_0 f g l u s))


def c73_39 (f g l u s : ℝ) : ℝ := ((c71_18 f g l u s)*(c72_3 f g l u s)) + ((c71_19 f g l u s)*(c72_2 f g l u s)) + ((c71_21 f g l u s)*(c72_1 f g l u s)) + ((c71_22 f g l u s)*(c72_0 f g l u s))


def c73_40 (f g l u s : ℝ) : ℝ := ((c71_19 f g l u s)*(c72_3 f g l u s)) + ((c71_22 f g l u s)*(c72_1 f g l u s))


def c73_41 (f g l u s : ℝ) : ℝ := ((c71_20 f g l u s)*(c72_2 f g l u s))


def c73_42 (f g l u s : ℝ) : ℝ := ((c71_20 f g l u s)*(c72_3 f g l u s)) + ((c71_21 f g l u s)*(c72_2 f g l u s))


def c73_43 (f g l u s : ℝ) : ℝ := ((c71_21 f g l u s)*(c72_3 f g l u s)) + ((c71_22 f g l u s)*(c72_2 f g l u s))


def c73_44 (f g l u s : ℝ) : ℝ := ((c71_22 f g l u s)*(c72_3 f g l u s))


def c73_45 (f g l u s : ℝ) : ℝ := ((c71_23 f g l u s)*(c72_0 f g l u s))


def c73_46 (f g l u s : ℝ) : ℝ := ((c71_23 f g l u s)*(c72_1 f g l u s)) + ((c71_24 f g l u s)*(c72_0 f g l u s))


def c73_47 (f g l u s : ℝ) : ℝ := ((c71_24 f g l u s)*(c72_1 f g l u s))


def c73_48 (f g l u s : ℝ) : ℝ := ((c71_23 f g l u s)*(c72_2 f g l u s)) + ((c71_25 f g l u s)*(c72_0 f g l u s))


def c73_49 (f g l u s : ℝ) : ℝ := ((c71_23 f g l u s)*(c72_3 f g l u s)) + ((c71_24 f g l u s)*(c72_2 f g l u s)) + ((c71_25 f g l u s)*(c72_1 f g l u s)) + ((c71_26 f g l u s)*(c72_0 f g l u s))


def c73_50 (f g l u s : ℝ) : ℝ := ((c71_24 f g l u s)*(c72_3 f g l u s)) + ((c71_26 f g l u s)*(c72_1 f g l u s))


def c73_51 (f g l u s : ℝ) : ℝ := ((c71_25 f g l u s)*(c72_2 f g l u s))


def c73_52 (f g l u s : ℝ) : ℝ := ((c71_25 f g l u s)*(c72_3 f g l u s)) + ((c71_26 f g l u s)*(c72_2 f g l u s))


def c73_53 (f g l u s : ℝ) : ℝ := ((c71_26 f g l u s)*(c72_3 f g l u s))


def c73_54 (f g l u s : ℝ) : ℝ := ((c71_27 f g l u s)*(c72_0 f g l u s))


def c73_55 (f g l u s : ℝ) : ℝ := ((c71_27 f g l u s)*(c72_1 f g l u s)) + ((c71_28 f g l u s)*(c72_0 f g l u s))


def c73_56 (f g l u s : ℝ) : ℝ := ((c71_28 f g l u s)*(c72_1 f g l u s)) + ((c71_29 f g l u s)*(c72_0 f g l u s))


def c73_57 (f g l u s : ℝ) : ℝ := ((c71_29 f g l u s)*(c72_1 f g l u s))


def c73_58 (f g l u s : ℝ) : ℝ := ((c71_27 f g l u s)*(c72_2 f g l u s)) + ((c71_30 f g l u s)*(c72_0 f g l u s))


def c73_59 (f g l u s : ℝ) : ℝ := ((c71_27 f g l u s)*(c72_3 f g l u s)) + ((c71_28 f g l u s)*(c72_2 f g l u s)) + ((c71_30 f g l u s)*(c72_1 f g l u s)) + ((c71_31 f g l u s)*(c72_0 f g l u s))


def c73_60 (f g l u s : ℝ) : ℝ := ((c71_28 f g l u s)*(c72_3 f g l u s)) + ((c71_31 f g l u s)*(c72_1 f g l u s)) + ((c71_29 f g l u s)*(c72_2 f g l u s)) + ((c71_32 f g l u s)*(c72_0 f g l u s))


def c73_61 (f g l u s : ℝ) : ℝ := ((c71_29 f g l u s)*(c72_3 f g l u s)) + ((c71_32 f g l u s)*(c72_1 f g l u s))


def c73_62 (f g l u s : ℝ) : ℝ := ((c71_30 f g l u s)*(c72_2 f g l u s)) + ((c71_33 f g l u s)*(c72_0 f g l u s))


def c73_63 (f g l u s : ℝ) : ℝ := ((c71_30 f g l u s)*(c72_3 f g l u s)) + ((c71_31 f g l u s)*(c72_2 f g l u s)) + ((c71_33 f g l u s)*(c72_1 f g l u s)) + ((c71_34 f g l u s)*(c72_0 f g l u s))


def c73_64 (f g l u s : ℝ) : ℝ := ((c71_31 f g l u s)*(c72_3 f g l u s)) + ((c71_32 f g l u s)*(c72_2 f g l u s)) + ((c71_34 f g l u s)*(c72_1 f g l u s)) + ((c71_35 f g l u s)*(c72_0 f g l u s))


def c73_65 (f g l u s : ℝ) : ℝ := ((c71_32 f g l u s)*(c72_3 f g l u s)) + ((c71_35 f g l u s)*(c72_1 f g l u s))


def c73_66 (f g l u s : ℝ) : ℝ := ((c71_33 f g l u s)*(c72_2 f g l u s))


def c73_67 (f g l u s : ℝ) : ℝ := ((c71_33 f g l u s)*(c72_3 f g l u s)) + ((c71_34 f g l u s)*(c72_2 f g l u s))


def c73_68 (f g l u s : ℝ) : ℝ := ((c71_34 f g l u s)*(c72_3 f g l u s)) + ((c71_35 f g l u s)*(c72_2 f g l u s))


def c73_69 (f g l u s : ℝ) : ℝ := ((c71_35 f g l u s)*(c72_3 f g l u s))


def p73 (a E f g l u z s w : ℝ) : ℝ := (c73_0 f g l u s)*(1) + (c73_1 f g l u s)*(w) + (c73_2 f g l u s)*(w^2) + (c73_3 f g l u s)*(w^3) + (c73_4 f g l u s)*(E) + (c73_5 f g l u s)*(E*w) + (c73_6 f g l u s)*(E*w^2) + (c73_7 f g l u s)*(E*w^3) + (c73_8 f g l u s)*(E^2) + (c73_9 f g l u s)*(E^2*w) + (c73_10 f g l u s)*(E^2*w^2) + (c73_11 f g l u s)*(E^2*w^3) + (c73_12 f g l u s)*(E^3) + (c73_13 f g l u s)*(E^3*w) + (c73_14 f g l u s)*(E^3*w^2) + (c73_15 f g l u s)*(E^3*w^3) + (c73_16 f g l u s)*(z) + (c73_17 f g l u s)*(z*w) + (c73_18 f g l u s)*(z*w^2) + (c73_19 f g l u s)*(z*E) + (c73_20 f g l u s)*(z*E*w) + (c73_21 f g l u s)*(z*E*w^2) + (c73_22 f g l u s)*(z*E^2) + (c73_23 f g l u s)*(z*E^2*w) + (c73_24 f g l u s)*(z*E^2*w^2) + (c73_25 f g l u s)*(z^2) + (c73_26 f g l u s)*(z^2*w) + (c73_27 f g l u s)*(z^2*E) + (c73_28 f g l u s)*(z^2*E*w) + (c73_29 f g l u s)*(a) + (c73_30 f g l u s)*(a*w) + (c73_31 f g l u s)*(a*w^2) + (c73_32 f g l u s)*(a*w^3) + (c73_33 f g l u s)*(a*E) + (c73_34 f g l u s)*(a*E*w) + (c73_35 f g l u s)*(a*E*w^2) + (c73_36 f g l u s)*(a*E*w^3) + (c73_37 f g l u s)*(a*E^2) + (c73_38 f g l u s)*(a*E^2*w) + (c73_39 f g l u s)*(a*E^2*w^2) + (c73_40 f g l u s)*(a*E^2*w^3) + (c73_41 f g l u s)*(a*E^3) + (c73_42 f g l u s)*(a*E^3*w) + (c73_43 f g l u s)*(a*E^3*w^2) + (c73_44 f g l u s)*(a*E^3*w^3) + (c73_45 f g l u s)*(a*z) + (c73_46 f g l u s)*(a*z*w) + (c73_47 f g l u s)*(a*z*w^2) + (c73_48 f g l u s)*(a*z*E) + (c73_49 f g l u s)*(a*z*E*w) + (c73_50 f g l u s)*(a*z*E*w^2) + (c73_51 f g l u s)*(a*z*E^2) + (c73_52 f g l u s)*(a*z*E^2*w) + (c73_53 f g l u s)*(a*z*E^2*w^2) + (c73_54 f g l u s)*(a^2) + (c73_55 f g l u s)*(a^2*w) + (c73_56 f g l u s)*(a^2*w^2) + (c73_57 f g l u s)*(a^2*w^3) + (c73_58 f g l u s)*(a^2*E) + (c73_59 f g l u s)*(a^2*E*w) + (c73_60 f g l u s)*(a^2*E*w^2) + (c73_61 f g l u s)*(a^2*E*w^3) + (c73_62 f g l u s)*(a^2*E^2) + (c73_63 f g l u s)*(a^2*E^2*w) + (c73_64 f g l u s)*(a^2*E^2*w^2) + (c73_65 f g l u s)*(a^2*E^2*w^3) + (c73_66 f g l u s)*(a^2*E^3) + (c73_67 f g l u s)*(a^2*E^3*w) + (c73_68 f g l u s)*(a^2*E^3*w^2) + (c73_69 f g l u s)*(a^2*E^3*w^3)


def n74 (a E f g l u z s w : ℝ) : ℝ := (b3 f g l u s) * (n1 a E f g l u z s w)


def c74_0 (f g l u s : ℝ) : ℝ := ((b3 f g l u s)*(c1_0 f g l u s))


def p74 (a E f g l u z s w : ℝ) : ℝ := (c74_0 f g l u s)*(E)


def n75 (a E f g l u z s w : ℝ) : ℝ := (n74 a E f g l u z s w) * (n6 a E f g l u z s w)


def c75_0 (f g l u s : ℝ) : ℝ := ((c74_0 f g l u s)*(c6_0 f g l u s))


def p75 (a E f g l u z s w : ℝ) : ℝ := (c75_0 f g l u s)*(z*E)


def n76 (a E f g l u z s w : ℝ) : ℝ := (n75 a E f g l u z s w) * (n58 a E f g l u z s w)


def c76_0 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_0 f g l u s))


def c76_1 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_1 f g l u s))


def c76_2 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_2 f g l u s))


def c76_3 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_3 f g l u s))


def c76_4 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_4 f g l u s))


def c76_5 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_5 f g l u s))


def c76_6 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_6 f g l u s))


def c76_7 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_7 f g l u s))


def c76_8 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_8 f g l u s))


def c76_9 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_9 f g l u s))


def c76_10 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_10 f g l u s))


def c76_11 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_11 f g l u s))


def c76_12 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_12 f g l u s))


def c76_13 (f g l u s : ℝ) : ℝ := ((c75_0 f g l u s)*(c58_13 f g l u s))


def p76 (a E f g l u z s w : ℝ) : ℝ := (c76_0 f g l u s)*(z*E) + (c76_1 f g l u s)*(z*E*w) + (c76_2 f g l u s)*(z*E*w^2) + (c76_3 f g l u s)*(z*E^2) + (c76_4 f g l u s)*(z*E^2*w) + (c76_5 f g l u s)*(z*E^2*w^2) + (c76_6 f g l u s)*(z^2*E) + (c76_7 f g l u s)*(z^2*E*w) + (c76_8 f g l u s)*(a*z*E) + (c76_9 f g l u s)*(a*z*E*w) + (c76_10 f g l u s)*(a*z*E*w^2) + (c76_11 f g l u s)*(a*z*E^2) + (c76_12 f g l u s)*(a*z*E^2*w) + (c76_13 f g l u s)*(a*z*E^2*w^2)


def n77 (a E f g l u z s w : ℝ) : ℝ := (n76 a E f g l u z s w) * (b5 f g l u s)


def c77_0 (f g l u s : ℝ) : ℝ := ((c76_0 f g l u s)*(b5 f g l u s))


def c77_1 (f g l u s : ℝ) : ℝ := ((c76_1 f g l u s)*(b5 f g l u s))


def c77_2 (f g l u s : ℝ) : ℝ := ((c76_2 f g l u s)*(b5 f g l u s))


def c77_3 (f g l u s : ℝ) : ℝ := ((c76_3 f g l u s)*(b5 f g l u s))


def c77_4 (f g l u s : ℝ) : ℝ := ((c76_4 f g l u s)*(b5 f g l u s))


def c77_5 (f g l u s : ℝ) : ℝ := ((c76_5 f g l u s)*(b5 f g l u s))


def c77_6 (f g l u s : ℝ) : ℝ := ((c76_6 f g l u s)*(b5 f g l u s))


def c77_7 (f g l u s : ℝ) : ℝ := ((c76_7 f g l u s)*(b5 f g l u s))


def c77_8 (f g l u s : ℝ) : ℝ := ((c76_8 f g l u s)*(b5 f g l u s))


def c77_9 (f g l u s : ℝ) : ℝ := ((c76_9 f g l u s)*(b5 f g l u s))


def c77_10 (f g l u s : ℝ) : ℝ := ((c76_10 f g l u s)*(b5 f g l u s))


def c77_11 (f g l u s : ℝ) : ℝ := ((c76_11 f g l u s)*(b5 f g l u s))


def c77_12 (f g l u s : ℝ) : ℝ := ((c76_12 f g l u s)*(b5 f g l u s))


def c77_13 (f g l u s : ℝ) : ℝ := ((c76_13 f g l u s)*(b5 f g l u s))


def p77 (a E f g l u z s w : ℝ) : ℝ := (c77_0 f g l u s)*(z*E) + (c77_1 f g l u s)*(z*E*w) + (c77_2 f g l u s)*(z*E*w^2) + (c77_3 f g l u s)*(z*E^2) + (c77_4 f g l u s)*(z*E^2*w) + (c77_5 f g l u s)*(z*E^2*w^2) + (c77_6 f g l u s)*(z^2*E) + (c77_7 f g l u s)*(z^2*E*w) + (c77_8 f g l u s)*(a*z*E) + (c77_9 f g l u s)*(a*z*E*w) + (c77_10 f g l u s)*(a*z*E*w^2) + (c77_11 f g l u s)*(a*z*E^2) + (c77_12 f g l u s)*(a*z*E^2*w) + (c77_13 f g l u s)*(a*z*E^2*w^2)


def n78 (a E f g l u z s w : ℝ) : ℝ := (n77 a E f g l u z s w) * (b11 f g l u s)


def c78_0 (f g l u s : ℝ) : ℝ := ((c77_0 f g l u s)*(b11 f g l u s))


def c78_1 (f g l u s : ℝ) : ℝ := ((c77_1 f g l u s)*(b11 f g l u s))


def c78_2 (f g l u s : ℝ) : ℝ := ((c77_2 f g l u s)*(b11 f g l u s))


def c78_3 (f g l u s : ℝ) : ℝ := ((c77_3 f g l u s)*(b11 f g l u s))


def c78_4 (f g l u s : ℝ) : ℝ := ((c77_4 f g l u s)*(b11 f g l u s))


def c78_5 (f g l u s : ℝ) : ℝ := ((c77_5 f g l u s)*(b11 f g l u s))


def c78_6 (f g l u s : ℝ) : ℝ := ((c77_6 f g l u s)*(b11 f g l u s))


def c78_7 (f g l u s : ℝ) : ℝ := ((c77_7 f g l u s)*(b11 f g l u s))


def c78_8 (f g l u s : ℝ) : ℝ := ((c77_8 f g l u s)*(b11 f g l u s))


def c78_9 (f g l u s : ℝ) : ℝ := ((c77_9 f g l u s)*(b11 f g l u s))


def c78_10 (f g l u s : ℝ) : ℝ := ((c77_10 f g l u s)*(b11 f g l u s))


def c78_11 (f g l u s : ℝ) : ℝ := ((c77_11 f g l u s)*(b11 f g l u s))


def c78_12 (f g l u s : ℝ) : ℝ := ((c77_12 f g l u s)*(b11 f g l u s))


def c78_13 (f g l u s : ℝ) : ℝ := ((c77_13 f g l u s)*(b11 f g l u s))


def p78 (a E f g l u z s w : ℝ) : ℝ := (c78_0 f g l u s)*(z*E) + (c78_1 f g l u s)*(z*E*w) + (c78_2 f g l u s)*(z*E*w^2) + (c78_3 f g l u s)*(z*E^2) + (c78_4 f g l u s)*(z*E^2*w) + (c78_5 f g l u s)*(z*E^2*w^2) + (c78_6 f g l u s)*(z^2*E) + (c78_7 f g l u s)*(z^2*E*w) + (c78_8 f g l u s)*(a*z*E) + (c78_9 f g l u s)*(a*z*E*w) + (c78_10 f g l u s)*(a*z*E*w^2) + (c78_11 f g l u s)*(a*z*E^2) + (c78_12 f g l u s)*(a*z*E^2*w) + (c78_13 f g l u s)*(a*z*E^2*w^2)


def n79 (a E f g l u z s w : ℝ) : ℝ := (n78 a E f g l u z s w) * (b13 f g l u s)


def c79_0 (f g l u s : ℝ) : ℝ := ((c78_0 f g l u s)*(b13 f g l u s))


def c79_1 (f g l u s : ℝ) : ℝ := ((c78_1 f g l u s)*(b13 f g l u s))


def c79_2 (f g l u s : ℝ) : ℝ := ((c78_2 f g l u s)*(b13 f g l u s))


def c79_3 (f g l u s : ℝ) : ℝ := ((c78_3 f g l u s)*(b13 f g l u s))


def c79_4 (f g l u s : ℝ) : ℝ := ((c78_4 f g l u s)*(b13 f g l u s))


def c79_5 (f g l u s : ℝ) : ℝ := ((c78_5 f g l u s)*(b13 f g l u s))


def c79_6 (f g l u s : ℝ) : ℝ := ((c78_6 f g l u s)*(b13 f g l u s))


def c79_7 (f g l u s : ℝ) : ℝ := ((c78_7 f g l u s)*(b13 f g l u s))


def c79_8 (f g l u s : ℝ) : ℝ := ((c78_8 f g l u s)*(b13 f g l u s))


def c79_9 (f g l u s : ℝ) : ℝ := ((c78_9 f g l u s)*(b13 f g l u s))


def c79_10 (f g l u s : ℝ) : ℝ := ((c78_10 f g l u s)*(b13 f g l u s))


def c79_11 (f g l u s : ℝ) : ℝ := ((c78_11 f g l u s)*(b13 f g l u s))


def c79_12 (f g l u s : ℝ) : ℝ := ((c78_12 f g l u s)*(b13 f g l u s))


def c79_13 (f g l u s : ℝ) : ℝ := ((c78_13 f g l u s)*(b13 f g l u s))


def p79 (a E f g l u z s w : ℝ) : ℝ := (c79_0 f g l u s)*(z*E) + (c79_1 f g l u s)*(z*E*w) + (c79_2 f g l u s)*(z*E*w^2) + (c79_3 f g l u s)*(z*E^2) + (c79_4 f g l u s)*(z*E^2*w) + (c79_5 f g l u s)*(z*E^2*w^2) + (c79_6 f g l u s)*(z^2*E) + (c79_7 f g l u s)*(z^2*E*w) + (c79_8 f g l u s)*(a*z*E) + (c79_9 f g l u s)*(a*z*E*w) + (c79_10 f g l u s)*(a*z*E*w^2) + (c79_11 f g l u s)*(a*z*E^2) + (c79_12 f g l u s)*(a*z*E^2*w) + (c79_13 f g l u s)*(a*z*E^2*w^2)


def n80 (a E f g l u z s w : ℝ) : ℝ := (-(n79 a E f g l u z s w))


def c80_0 (f g l u s : ℝ) : ℝ := (-(c79_0 f g l u s))


def c80_1 (f g l u s : ℝ) : ℝ := (-(c79_1 f g l u s))


def c80_2 (f g l u s : ℝ) : ℝ := (-(c79_2 f g l u s))


def c80_3 (f g l u s : ℝ) : ℝ := (-(c79_3 f g l u s))


def c80_4 (f g l u s : ℝ) : ℝ := (-(c79_4 f g l u s))


def c80_5 (f g l u s : ℝ) : ℝ := (-(c79_5 f g l u s))


def c80_6 (f g l u s : ℝ) : ℝ := (-(c79_6 f g l u s))


def c80_7 (f g l u s : ℝ) : ℝ := (-(c79_7 f g l u s))


def c80_8 (f g l u s : ℝ) : ℝ := (-(c79_8 f g l u s))


def c80_9 (f g l u s : ℝ) : ℝ := (-(c79_9 f g l u s))


def c80_10 (f g l u s : ℝ) : ℝ := (-(c79_10 f g l u s))


def c80_11 (f g l u s : ℝ) : ℝ := (-(c79_11 f g l u s))


def c80_12 (f g l u s : ℝ) : ℝ := (-(c79_12 f g l u s))


def c80_13 (f g l u s : ℝ) : ℝ := (-(c79_13 f g l u s))


def p80 (a E f g l u z s w : ℝ) : ℝ := (c80_0 f g l u s)*(z*E) + (c80_1 f g l u s)*(z*E*w) + (c80_2 f g l u s)*(z*E*w^2) + (c80_3 f g l u s)*(z*E^2) + (c80_4 f g l u s)*(z*E^2*w) + (c80_5 f g l u s)*(z*E^2*w^2) + (c80_6 f g l u s)*(z^2*E) + (c80_7 f g l u s)*(z^2*E*w) + (c80_8 f g l u s)*(a*z*E) + (c80_9 f g l u s)*(a*z*E*w) + (c80_10 f g l u s)*(a*z*E*w^2) + (c80_11 f g l u s)*(a*z*E^2) + (c80_12 f g l u s)*(a*z*E^2*w) + (c80_13 f g l u s)*(a*z*E^2*w^2)


def n81 (a E f g l u z s w : ℝ) : ℝ := (n73 a E f g l u z s w) + (n80 a E f g l u z s w)


def c81_0 (f g l u s : ℝ) : ℝ := (c73_0 f g l u s)


def c81_1 (f g l u s : ℝ) : ℝ := (c73_1 f g l u s)


def c81_2 (f g l u s : ℝ) : ℝ := (c73_2 f g l u s)


def c81_3 (f g l u s : ℝ) : ℝ := (c73_3 f g l u s)


def c81_4 (f g l u s : ℝ) : ℝ := (c73_4 f g l u s)


def c81_5 (f g l u s : ℝ) : ℝ := (c73_5 f g l u s)


def c81_6 (f g l u s : ℝ) : ℝ := (c73_6 f g l u s)


def c81_7 (f g l u s : ℝ) : ℝ := (c73_7 f g l u s)


def c81_8 (f g l u s : ℝ) : ℝ := (c73_8 f g l u s)


def c81_9 (f g l u s : ℝ) : ℝ := (c73_9 f g l u s)


def c81_10 (f g l u s : ℝ) : ℝ := (c73_10 f g l u s)


def c81_11 (f g l u s : ℝ) : ℝ := (c73_11 f g l u s)


def c81_12 (f g l u s : ℝ) : ℝ := (c73_12 f g l u s)


def c81_13 (f g l u s : ℝ) : ℝ := (c73_13 f g l u s)


def c81_14 (f g l u s : ℝ) : ℝ := (c73_14 f g l u s)


def c81_15 (f g l u s : ℝ) : ℝ := (c73_15 f g l u s)


def c81_16 (f g l u s : ℝ) : ℝ := (c73_16 f g l u s)


def c81_17 (f g l u s : ℝ) : ℝ := (c73_17 f g l u s)


def c81_18 (f g l u s : ℝ) : ℝ := (c73_18 f g l u s)


def c81_19 (f g l u s : ℝ) : ℝ := (c73_19 f g l u s) + (c80_0 f g l u s)


def c81_20 (f g l u s : ℝ) : ℝ := (c73_20 f g l u s) + (c80_1 f g l u s)


def c81_21 (f g l u s : ℝ) : ℝ := (c73_21 f g l u s) + (c80_2 f g l u s)


def c81_22 (f g l u s : ℝ) : ℝ := (c73_22 f g l u s) + (c80_3 f g l u s)


def c81_23 (f g l u s : ℝ) : ℝ := (c73_23 f g l u s) + (c80_4 f g l u s)


def c81_24 (f g l u s : ℝ) : ℝ := (c73_24 f g l u s) + (c80_5 f g l u s)


def c81_25 (f g l u s : ℝ) : ℝ := (c73_25 f g l u s)


def c81_26 (f g l u s : ℝ) : ℝ := (c73_26 f g l u s)


def c81_27 (f g l u s : ℝ) : ℝ := (c73_27 f g l u s) + (c80_6 f g l u s)


def c81_28 (f g l u s : ℝ) : ℝ := (c73_28 f g l u s) + (c80_7 f g l u s)


def c81_29 (f g l u s : ℝ) : ℝ := (c73_29 f g l u s)


def c81_30 (f g l u s : ℝ) : ℝ := (c73_30 f g l u s)


def c81_31 (f g l u s : ℝ) : ℝ := (c73_31 f g l u s)


def c81_32 (f g l u s : ℝ) : ℝ := (c73_32 f g l u s)


def c81_33 (f g l u s : ℝ) : ℝ := (c73_33 f g l u s)


def c81_34 (f g l u s : ℝ) : ℝ := (c73_34 f g l u s)


def c81_35 (f g l u s : ℝ) : ℝ := (c73_35 f g l u s)


def c81_36 (f g l u s : ℝ) : ℝ := (c73_36 f g l u s)


def c81_37 (f g l u s : ℝ) : ℝ := (c73_37 f g l u s)


def c81_38 (f g l u s : ℝ) : ℝ := (c73_38 f g l u s)


def c81_39 (f g l u s : ℝ) : ℝ := (c73_39 f g l u s)


def c81_40 (f g l u s : ℝ) : ℝ := (c73_40 f g l u s)


def c81_41 (f g l u s : ℝ) : ℝ := (c73_41 f g l u s)


def c81_42 (f g l u s : ℝ) : ℝ := (c73_42 f g l u s)


def c81_43 (f g l u s : ℝ) : ℝ := (c73_43 f g l u s)


def c81_44 (f g l u s : ℝ) : ℝ := (c73_44 f g l u s)


def c81_45 (f g l u s : ℝ) : ℝ := (c73_45 f g l u s)


def c81_46 (f g l u s : ℝ) : ℝ := (c73_46 f g l u s)


def c81_47 (f g l u s : ℝ) : ℝ := (c73_47 f g l u s)


def c81_48 (f g l u s : ℝ) : ℝ := (c73_48 f g l u s) + (c80_8 f g l u s)


def c81_49 (f g l u s : ℝ) : ℝ := (c73_49 f g l u s) + (c80_9 f g l u s)


def c81_50 (f g l u s : ℝ) : ℝ := (c73_50 f g l u s) + (c80_10 f g l u s)


def c81_51 (f g l u s : ℝ) : ℝ := (c73_51 f g l u s) + (c80_11 f g l u s)


def c81_52 (f g l u s : ℝ) : ℝ := (c73_52 f g l u s) + (c80_12 f g l u s)


def c81_53 (f g l u s : ℝ) : ℝ := (c73_53 f g l u s) + (c80_13 f g l u s)


def c81_54 (f g l u s : ℝ) : ℝ := (c73_54 f g l u s)


def c81_55 (f g l u s : ℝ) : ℝ := (c73_55 f g l u s)


def c81_56 (f g l u s : ℝ) : ℝ := (c73_56 f g l u s)


def c81_57 (f g l u s : ℝ) : ℝ := (c73_57 f g l u s)


def c81_58 (f g l u s : ℝ) : ℝ := (c73_58 f g l u s)


def c81_59 (f g l u s : ℝ) : ℝ := (c73_59 f g l u s)


def c81_60 (f g l u s : ℝ) : ℝ := (c73_60 f g l u s)


def c81_61 (f g l u s : ℝ) : ℝ := (c73_61 f g l u s)


def c81_62 (f g l u s : ℝ) : ℝ := (c73_62 f g l u s)


def c81_63 (f g l u s : ℝ) : ℝ := (c73_63 f g l u s)


def c81_64 (f g l u s : ℝ) : ℝ := (c73_64 f g l u s)


def c81_65 (f g l u s : ℝ) : ℝ := (c73_65 f g l u s)


def c81_66 (f g l u s : ℝ) : ℝ := (c73_66 f g l u s)


def c81_67 (f g l u s : ℝ) : ℝ := (c73_67 f g l u s)


def c81_68 (f g l u s : ℝ) : ℝ := (c73_68 f g l u s)


def c81_69 (f g l u s : ℝ) : ℝ := (c73_69 f g l u s)


def p81 (a E f g l u z s w : ℝ) : ℝ := (c81_0 f g l u s)*(1) + (c81_1 f g l u s)*(w) + (c81_2 f g l u s)*(w^2) + (c81_3 f g l u s)*(w^3) + (c81_4 f g l u s)*(E) + (c81_5 f g l u s)*(E*w) + (c81_6 f g l u s)*(E*w^2) + (c81_7 f g l u s)*(E*w^3) + (c81_8 f g l u s)*(E^2) + (c81_9 f g l u s)*(E^2*w) + (c81_10 f g l u s)*(E^2*w^2) + (c81_11 f g l u s)*(E^2*w^3) + (c81_12 f g l u s)*(E^3) + (c81_13 f g l u s)*(E^3*w) + (c81_14 f g l u s)*(E^3*w^2) + (c81_15 f g l u s)*(E^3*w^3) + (c81_16 f g l u s)*(z) + (c81_17 f g l u s)*(z*w) + (c81_18 f g l u s)*(z*w^2) + (c81_19 f g l u s)*(z*E) + (c81_20 f g l u s)*(z*E*w) + (c81_21 f g l u s)*(z*E*w^2) + (c81_22 f g l u s)*(z*E^2) + (c81_23 f g l u s)*(z*E^2*w) + (c81_24 f g l u s)*(z*E^2*w^2) + (c81_25 f g l u s)*(z^2) + (c81_26 f g l u s)*(z^2*w) + (c81_27 f g l u s)*(z^2*E) + (c81_28 f g l u s)*(z^2*E*w) + (c81_29 f g l u s)*(a) + (c81_30 f g l u s)*(a*w) + (c81_31 f g l u s)*(a*w^2) + (c81_32 f g l u s)*(a*w^3) + (c81_33 f g l u s)*(a*E) + (c81_34 f g l u s)*(a*E*w) + (c81_35 f g l u s)*(a*E*w^2) + (c81_36 f g l u s)*(a*E*w^3) + (c81_37 f g l u s)*(a*E^2) + (c81_38 f g l u s)*(a*E^2*w) + (c81_39 f g l u s)*(a*E^2*w^2) + (c81_40 f g l u s)*(a*E^2*w^3) + (c81_41 f g l u s)*(a*E^3) + (c81_42 f g l u s)*(a*E^3*w) + (c81_43 f g l u s)*(a*E^3*w^2) + (c81_44 f g l u s)*(a*E^3*w^3) + (c81_45 f g l u s)*(a*z) + (c81_46 f g l u s)*(a*z*w) + (c81_47 f g l u s)*(a*z*w^2) + (c81_48 f g l u s)*(a*z*E) + (c81_49 f g l u s)*(a*z*E*w) + (c81_50 f g l u s)*(a*z*E*w^2) + (c81_51 f g l u s)*(a*z*E^2) + (c81_52 f g l u s)*(a*z*E^2*w) + (c81_53 f g l u s)*(a*z*E^2*w^2) + (c81_54 f g l u s)*(a^2) + (c81_55 f g l u s)*(a^2*w) + (c81_56 f g l u s)*(a^2*w^2) + (c81_57 f g l u s)*(a^2*w^3) + (c81_58 f g l u s)*(a^2*E) + (c81_59 f g l u s)*(a^2*E*w) + (c81_60 f g l u s)*(a^2*E*w^2) + (c81_61 f g l u s)*(a^2*E*w^3) + (c81_62 f g l u s)*(a^2*E^2) + (c81_63 f g l u s)*(a^2*E^2*w) + (c81_64 f g l u s)*(a^2*E^2*w^2) + (c81_65 f g l u s)*(a^2*E^2*w^3) + (c81_66 f g l u s)*(a^2*E^3) + (c81_67 f g l u s)*(a^2*E^3*w) + (c81_68 f g l u s)*(a^2*E^3*w^2) + (c81_69 f g l u s)*(a^2*E^3*w^3)


end

end Maths.SixSpeciesClassification.BulkDistinct.HighSplitCoefficient
