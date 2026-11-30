import Maths.SixSpeciesClassification.BulkDistinctLowGeSharedSigns
namespace Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
theorem lowge_positive (a E f l x y z s v : ℝ) (ha:0<a) (hE:0<E) (hf:0<f) (hl:0<l) (hx:0<x) (hy:0<y) (hz:0<z) (hs:0≤s) (hv:0≤v) : 0<n88 a E f l x y z s v := by
  exact Maths.SixSpeciesClassification.BulkDistinct.LowGeSharedSigns.lowge_positive a E f l x y z s v ha hE hf hl hx hy hz hs hv
end Maths.SixSpeciesClassification.BulkDistinct.LowGeSplitCoefficient
