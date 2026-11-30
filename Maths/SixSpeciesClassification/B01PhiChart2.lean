import Maths.SixSpeciesClassification.B01PhiChart2Composition6

import Maths.SixSpeciesClassification.B01PhiChart2Signs0

import Maths.SixSpeciesClassification.B01PhiChart2Signs1

import Maths.SixSpeciesClassification.B01PhiChart2Signs2

import Maths.SixSpeciesClassification.B01PhiChart2Signs3

import Maths.SixSpeciesClassification.B01PhiChart2Signs4

import Maths.SixSpeciesClassification.B01PhiChart2Signs5

import Maths.SixSpeciesClassification.B01PhiChart2Signs6

import Maths.SixSpeciesClassification.B01PhiChart2Signs7

import Maths.SixSpeciesClassification.B01PhiChart2Signs8

import Maths.SixSpeciesClassification.B01PhiChart2Signs9

import Maths.SixSpeciesClassification.B01PhiChart2Signs10

import Maths.SixSpeciesClassification.B01PhiChart2Signs11

import Maths.SixSpeciesClassification.B01PhiChart2Signs12

import Maths.SixSpeciesClassification.B01PhiChart2Signs13

import Maths.SixSpeciesClassification.B01PhiChart2Signs14

import Maths.SixSpeciesClassification.B01PhiChart2Signs15

import Maths.SixSpeciesClassification.B01PhiChart2Signs16

import Maths.SixSpeciesClassification.B01PhiChart2Signs17

import Maths.SixSpeciesClassification.B01PhiChart2Signs18

import Maths.SixSpeciesClassification.B01PhiChart2Signs19

import Maths.SixSpeciesClassification.B01PhiChart2Signs20

import Maths.SixSpeciesClassification.B01PhiChart2Signs21

import Maths.SixSpeciesClassification.B01PhiChart2Signs22

import Maths.SixSpeciesClassification.B01PhiChart2Signs23

import Maths.SixSpeciesClassification.B01PhiChart2Signs24

import Maths.SixSpeciesClassification.B01PhiChart2Signs25

import Maths.SixSpeciesClassification.B01PhiChart2Signs26

import Maths.SixSpeciesClassification.B01PhiChart2Signs27

import Maths.SixSpeciesClassification.B01PhiChart2Signs28

import Maths.SixSpeciesClassification.B01PhiChart2Signs29

import Maths.SixSpeciesClassification.B01PhiChart2Signs30

import Maths.SixSpeciesClassification.B01PhiChart2Signs31

import Maths.SixSpeciesClassification.B01PhiChart2Signs32

import Maths.SixSpeciesClassification.B01PhiChart2Signs33

import Maths.SixSpeciesClassification.B01PhiChart2Signs34

import Maths.SixSpeciesClassification.B01PhiChart2Signs35

import Maths.SixSpeciesClassification.B01PhiChart2Signs36

import Maths.SixSpeciesClassification.B01PhiChart2Signs37

import Maths.SixSpeciesClassification.B01PhiChart2Signs38

import Maths.SixSpeciesClassification.B01PhiChart2Signs39

import Maths.SixSpeciesClassification.B01PhiChart2Signs40

import Maths.SixSpeciesClassification.B01PhiChart2Signs41

import Maths.SixSpeciesClassification.B01PhiChart2Signs42

import Maths.SixSpeciesClassification.B01PhiChart2Signs43

import Maths.SixSpeciesClassification.B01PhiChart2Signs44

import Maths.SixSpeciesClassification.B01PhiChart2Signs45

import Maths.SixSpeciesClassification.B01PhiChart2Signs46

import Maths.SixSpeciesClassification.B01PhiChart2Signs47

import Maths.SixSpeciesClassification.B01PhiChart2Signs48

import Maths.SixSpeciesClassification.B01PhiChart2Signs49

import Maths.SixSpeciesClassification.B01PhiChart2Signs50

import Maths.SixSpeciesClassification.B01PhiChart2Signs51

import Maths.SixSpeciesClassification.B01PhiChart2Signs52

import Maths.SixSpeciesClassification.B01PhiChart2Signs53

import Maths.SixSpeciesClassification.B01PhiChart2Signs54

import Maths.SixSpeciesClassification.B01PhiChart2Signs55

import Maths.SixSpeciesClassification.B01PhiChart2Signs56

import Maths.SixSpeciesClassification.B01PhiChart2Signs57

import Maths.SixSpeciesClassification.B01PhiChart2Signs58

import Maths.SixSpeciesClassification.B01PhiChart2Signs59

import Maths.SixSpeciesClassification.B01PhiChart2Signs60

import Maths.SixSpeciesClassification.B01PhiChart2Signs61

namespace Maths.SixSpeciesClassification.B01Phi.Chart2

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem chart2_positive (a E f x c s g r m : ℝ) (ha:0≤a) (hE:0<E) (hf:0<f) (hx:0<x) (hc:0<c) (hs:0≤s) (hg:0<g) (hr:0<r) (hm:0<m) : 0<n85 a E f x c s g r m := by
  have hc0 := coeff_0 f x s r m hf hx hs hr hm
  have hc1 := coeff_1 f x s r m hf hx hs hr hm
  have hc2 := coeff_2 f x s r m hf hx hs hr hm
  have hc3 := coeff_3 f x s r m hf hx hs hr hm
  have hc4 := coeff_4 f x s r m hf hx hs hr hm
  have hc5 := coeff_5 f x s r m hf hx hs hr hm
  have hc6 := coeff_6 f x s r m hf hx hs hr hm
  have hc7 := coeff_7 f x s r m hf hx hs hr hm
  have hc8 := coeff_8 f x s r m hf hx hs hr hm
  have hc9 := coeff_9 f x s r m hf hx hs hr hm
  have hc10 := coeff_10 f x s r m hf hx hs hr hm
  have hc11 := coeff_11 f x s r m hf hx hs hr hm
  have hc12 := coeff_12 f x s r m hf hx hs hr hm
  have hc13 := coeff_13 f x s r m hf hx hs hr hm
  have hc14 := coeff_14 f x s r m hf hx hs hr hm
  have hc15 := coeff_15 f x s r m hf hx hs hr hm
  have hc16 := coeff_16 f x s r m hf hx hs hr hm
  have hc17 := coeff_17 f x s r m hf hx hs hr hm
  have hc18 := coeff_18 f x s r m hf hx hs hr hm
  have hc19 := coeff_19 f x s r m hf hx hs hr hm
  have hc20 := coeff_20 f x s r m hf hx hs hr hm
  have hc21 := coeff_21 f x s r m hf hx hs hr hm
  have hc22 := coeff_22 f x s r m hf hx hs hr hm
  have hc23 := coeff_23 f x s r m hf hx hs hr hm
  have hc24 := coeff_24 f x s r m hf hx hs hr hm
  have hc25 := coeff_25 f x s r m hf hx hs hr hm
  have hc26 := coeff_26 f x s r m hf hx hs hr hm
  have hc27 := coeff_27 f x s r m hf hx hs hr hm
  have hc28 := coeff_28 f x s r m hf hx hs hr hm
  have hc29 := coeff_29 f x s r m hf hx hs hr hm
  have hc30 := coeff_30 f x s r m hf hx hs hr hm
  have hc31 := coeff_31 f x s r m hf hx hs hr hm
  have hc32 := coeff_32 f x s r m hf hx hs hr hm
  have hc33 := coeff_33 f x s r m hf hx hs hr hm
  have hc34 := coeff_34 f x s r m hf hx hs hr hm
  have hc35 := coeff_35 f x s r m hf hx hs hr hm
  have hc36 := coeff_36 f x s r m hf hx hs hr hm
  have hc37 := coeff_37 f x s r m hf hx hs hr hm
  have hc38 := coeff_38 f x s r m hf hx hs hr hm
  have hc39 := coeff_39 f x s r m hf hx hs hr hm
  have hc40 := coeff_40 f x s r m hf hx hs hr hm
  have hc41 := coeff_41 f x s r m hf hx hs hr hm
  have hc42 := coeff_42 f x s r m hf hx hs hr hm
  have hc43 := coeff_43 f x s r m hf hx hs hr hm
  have hc44 := coeff_44 f x s r m hf hx hs hr hm
  have hc45 := coeff_45 f x s r m hf hx hs hr hm
  have hc46 := coeff_46 f x s r m hf hx hs hr hm
  have hc47 := coeff_47 f x s r m hf hx hs hr hm
  have hc48 := coeff_48 f x s r m hf hx hs hr hm
  have hc49 := coeff_49 f x s r m hf hx hs hr hm
  have hc50 := coeff_50 f x s r m hf hx hs hr hm
  have hc51 := coeff_51 f x s r m hf hx hs hr hm
  have hc52 := coeff_52 f x s r m hf hx hs hr hm
  have hc53 := coeff_53 f x s r m hf hx hs hr hm
  have hc54 := coeff_54 f x s r m hf hx hs hr hm
  have hc55 := coeff_55 f x s r m hf hx hs hr hm
  have hc56 := coeff_56 f x s r m hf hx hs hr hm
  have hc57 := coeff_57 f x s r m hf hx hs hr hm
  have hc58 := coeff_58 f x s r m hf hx hs hr hm
  have hc59 := coeff_59 f x s r m hf hx hs hr hm
  have hc60 := coeff_60 f x s r m hf hx hs hr hm
  have hc61 := coeff_61 f x s r m hf hx hs hr hm
  rw [n85_eq]
  unfold p85
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart2
