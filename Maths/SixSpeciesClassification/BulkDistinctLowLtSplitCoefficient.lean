import Maths.SixSpeciesClassification.BulkDistinctLowLtSharedSigns
namespace Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
theorem lowlt_positive (a E f x y z s v w : ℝ) (ha:0<a) (hE:0<E) (hf:0<f) (hx:0<x) (hy:0<y) (hz:0<z) (hs:0≤s) (hv:0<v) (hw:0<w) : 0<n97 a E f x y z s v w := by
  exact Maths.SixSpeciesClassification.BulkDistinct.LowLtSharedSigns.lowlt_positive a E f x y z s v w ha hE hf hx hy hz hs hv hw
end Maths.SixSpeciesClassification.BulkDistinct.LowLtSplitCoefficient
