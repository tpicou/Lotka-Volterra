import Maths.SixSpeciesClassification.B01PhiChart1Composition6

import Maths.SixSpeciesClassification.B01PhiChart1Signs0

import Maths.SixSpeciesClassification.B01PhiChart1Signs1

import Maths.SixSpeciesClassification.B01PhiChart1Signs2

import Maths.SixSpeciesClassification.B01PhiChart1Signs3

import Maths.SixSpeciesClassification.B01PhiChart1Signs4

import Maths.SixSpeciesClassification.B01PhiChart1Signs5

import Maths.SixSpeciesClassification.B01PhiChart1Signs6

import Maths.SixSpeciesClassification.B01PhiChart1Signs7

import Maths.SixSpeciesClassification.B01PhiChart1Signs8

import Maths.SixSpeciesClassification.B01PhiChart1Signs9

import Maths.SixSpeciesClassification.B01PhiChart1Signs10

import Maths.SixSpeciesClassification.B01PhiChart1Signs11

import Maths.SixSpeciesClassification.B01PhiChart1Signs12

import Maths.SixSpeciesClassification.B01PhiChart1Signs13

import Maths.SixSpeciesClassification.B01PhiChart1Signs14

import Maths.SixSpeciesClassification.B01PhiChart1Signs15

import Maths.SixSpeciesClassification.B01PhiChart1Signs16

import Maths.SixSpeciesClassification.B01PhiChart1Signs17

import Maths.SixSpeciesClassification.B01PhiChart1Signs18

import Maths.SixSpeciesClassification.B01PhiChart1Signs19

import Maths.SixSpeciesClassification.B01PhiChart1Signs20

import Maths.SixSpeciesClassification.B01PhiChart1Signs21

import Maths.SixSpeciesClassification.B01PhiChart1Signs22

import Maths.SixSpeciesClassification.B01PhiChart1Signs23

import Maths.SixSpeciesClassification.B01PhiChart1Signs24

import Maths.SixSpeciesClassification.B01PhiChart1Signs25

import Maths.SixSpeciesClassification.B01PhiChart1Signs26

import Maths.SixSpeciesClassification.B01PhiChart1Signs27

import Maths.SixSpeciesClassification.B01PhiChart1Signs28

import Maths.SixSpeciesClassification.B01PhiChart1Signs29

import Maths.SixSpeciesClassification.B01PhiChart1Signs30

import Maths.SixSpeciesClassification.B01PhiChart1Signs31

import Maths.SixSpeciesClassification.B01PhiChart1Signs32

import Maths.SixSpeciesClassification.B01PhiChart1Signs33

import Maths.SixSpeciesClassification.B01PhiChart1Signs34

import Maths.SixSpeciesClassification.B01PhiChart1Signs35

import Maths.SixSpeciesClassification.B01PhiChart1Signs36

import Maths.SixSpeciesClassification.B01PhiChart1Signs37

import Maths.SixSpeciesClassification.B01PhiChart1Signs38

import Maths.SixSpeciesClassification.B01PhiChart1Signs39

import Maths.SixSpeciesClassification.B01PhiChart1Signs40

import Maths.SixSpeciesClassification.B01PhiChart1Signs41

import Maths.SixSpeciesClassification.B01PhiChart1Signs42

import Maths.SixSpeciesClassification.B01PhiChart1Signs43

import Maths.SixSpeciesClassification.B01PhiChart1Signs44

import Maths.SixSpeciesClassification.B01PhiChart1Signs45

import Maths.SixSpeciesClassification.B01PhiChart1Signs46

import Maths.SixSpeciesClassification.B01PhiChart1Signs47

import Maths.SixSpeciesClassification.B01PhiChart1Signs48

import Maths.SixSpeciesClassification.B01PhiChart1Signs49

import Maths.SixSpeciesClassification.B01PhiChart1Signs50

import Maths.SixSpeciesClassification.B01PhiChart1Signs51

import Maths.SixSpeciesClassification.B01PhiChart1Signs52

import Maths.SixSpeciesClassification.B01PhiChart1Signs53

import Maths.SixSpeciesClassification.B01PhiChart1Signs54

import Maths.SixSpeciesClassification.B01PhiChart1Signs55

import Maths.SixSpeciesClassification.B01PhiChart1Signs56

import Maths.SixSpeciesClassification.B01PhiChart1Signs57

import Maths.SixSpeciesClassification.B01PhiChart1Signs58

import Maths.SixSpeciesClassification.B01PhiChart1Signs59

import Maths.SixSpeciesClassification.B01PhiChart1Signs60

import Maths.SixSpeciesClassification.B01PhiChart1Signs61

namespace Maths.SixSpeciesClassification.B01Phi.Chart1

noncomputable section

set_option linter.unusedVariables false

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem chart1_positive (a E f l x c s v t : ℝ) (ha:0≤a) (hE:0<E) (hf:0<f) (hl:0<l) (hx:0<x) (hc:0<c) (hs:0≤s) (hv:0≤v) (ht:0<t) : 0<n95 a E f l x c s v t := by
  have hc0 := coeff_0 f l x s v hf hl hx hs hv
  have hc1 := coeff_1 f l x s v hf hl hx hs hv
  have hc2 := coeff_2 f l x s v hf hl hx hs hv
  have hc3 := coeff_3 f l x s v hf hl hx hs hv
  have hc4 := coeff_4 f l x s v hf hl hx hs hv
  have hc5 := coeff_5 f l x s v hf hl hx hs hv
  have hc6 := coeff_6 f l x s v hf hl hx hs hv
  have hc7 := coeff_7 f l x s v hf hl hx hs hv
  have hc8 := coeff_8 f l x s v hf hl hx hs hv
  have hc9 := coeff_9 f l x s v hf hl hx hs hv
  have hc10 := coeff_10 f l x s v hf hl hx hs hv
  have hc11 := coeff_11 f l x s v hf hl hx hs hv
  have hc12 := coeff_12 f l x s v hf hl hx hs hv
  have hc13 := coeff_13 f l x s v hf hl hx hs hv
  have hc14 := coeff_14 f l x s v hf hl hx hs hv
  have hc15 := coeff_15 f l x s v hf hl hx hs hv
  have hc16 := coeff_16 f l x s v hf hl hx hs hv
  have hc17 := coeff_17 f l x s v hf hl hx hs hv
  have hc18 := coeff_18 f l x s v hf hl hx hs hv
  have hc19 := coeff_19 f l x s v hf hl hx hs hv
  have hc20 := coeff_20 f l x s v hf hl hx hs hv
  have hc21 := coeff_21 f l x s v hf hl hx hs hv
  have hc22 := coeff_22 f l x s v hf hl hx hs hv
  have hc23 := coeff_23 f l x s v hf hl hx hs hv
  have hc24 := coeff_24 f l x s v hf hl hx hs hv
  have hc25 := coeff_25 f l x s v hf hl hx hs hv
  have hc26 := coeff_26 f l x s v hf hl hx hs hv
  have hc27 := coeff_27 f l x s v hf hl hx hs hv
  have hc28 := coeff_28 f l x s v hf hl hx hs hv
  have hc29 := coeff_29 f l x s v hf hl hx hs hv
  have hc30 := coeff_30 f l x s v hf hl hx hs hv
  have hc31 := coeff_31 f l x s v hf hl hx hs hv
  have hc32 := coeff_32 f l x s v hf hl hx hs hv
  have hc33 := coeff_33 f l x s v hf hl hx hs hv
  have hc34 := coeff_34 f l x s v hf hl hx hs hv
  have hc35 := coeff_35 f l x s v hf hl hx hs hv
  have hc36 := coeff_36 f l x s v hf hl hx hs hv
  have hc37 := coeff_37 f l x s v hf hl hx hs hv
  have hc38 := coeff_38 f l x s v hf hl hx hs hv
  have hc39 := coeff_39 f l x s v hf hl hx hs hv
  have hc40 := coeff_40 f l x s v hf hl hx hs hv
  have hc41 := coeff_41 f l x s v hf hl hx hs hv
  have hc42 := coeff_42 f l x s v hf hl hx hs hv
  have hc43 := coeff_43 f l x s v hf hl hx hs hv
  have hc44 := coeff_44 f l x s v hf hl hx hs hv
  have hc45 := coeff_45 f l x s v hf hl hx hs hv
  have hc46 := coeff_46 f l x s v hf hl hx hs hv
  have hc47 := coeff_47 f l x s v hf hl hx hs hv
  have hc48 := coeff_48 f l x s v hf hl hx hs hv
  have hc49 := coeff_49 f l x s v hf hl hx hs hv
  have hc50 := coeff_50 f l x s v hf hl hx hs hv
  have hc51 := coeff_51 f l x s v hf hl hx hs hv
  have hc52 := coeff_52 f l x s v hf hl hx hs hv
  have hc53 := coeff_53 f l x s v hf hl hx hs hv
  have hc54 := coeff_54 f l x s v hf hl hx hs hv
  have hc55 := coeff_55 f l x s v hf hl hx hs hv
  have hc56 := coeff_56 f l x s v hf hl hx hs hv
  have hc57 := coeff_57 f l x s v hf hl hx hs hv
  have hc58 := coeff_58 f l x s v hf hl hx hs hv
  have hc59 := coeff_59 f l x s v hf hl hx hs hv
  have hc60 := coeff_60 f l x s v hf hl hx hs hv
  have hc61 := coeff_61 f l x s v hf hl hx hs hv
  rw [n95_eq]
  unfold p95
  positivity


end

end Maths.SixSpeciesClassification.B01Phi.Chart1
