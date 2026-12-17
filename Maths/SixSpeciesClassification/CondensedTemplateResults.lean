import Maths.SixSpeciesClassification.CondensedTemplateData
import Maths.SixSpeciesClassification.CondensedTemplateBound
import Maths.SixSpeciesClassification.CondensedExpansions
import Maths.SixSpeciesClassification.CondensedMatches

/-! All twelve templates. The products are compared by injective
monomial matches, with multiplicities, for arbitrary nonnegative magnitudes. -/
namespace Maths.SixSpeciesClassification.CondensedReturns

namespace Template0

theorem bound : (Template.mk 3 0x5ae0d0a48 0xa60c0000).Bound :=
  triangle_bound 0x5ae0d0a48 0xa60c0000 b0 b1 b2 A0 A1 A2
    cross0 cross1 cross2 diag0 diag1 diag2 match_bound

end Template0

namespace Template1

theorem bound : (Template.mk 3 0x14bde0230 0x1414c0000).Bound :=
  triangle_bound 0x14bde0230 0x1414c0000 b0 b1 b2 A0 A1 A2
    cross0 cross1 cross2 diag0 diag1 diag2 match_bound

end Template1

namespace Template2

theorem bound : (Template.mk 3 0x406d4be48 0x6140000).Bound :=
  triangle_bound 0x406d4be48 0x6140000 b0 b1 b2 A0 A1 A2
    cross0 cross1 cross2 diag0 diag1 diag2 match_bound

end Template2

namespace Template3

theorem bound : (Template.mk 3 0x4ad9e0648 0x4800c0000).Bound :=
  triangle_bound 0x4ad9e0648 0x4800c0000 b0 b1 b2 A0 A1 A2
    cross0 cross1 cross2 diag0 diag1 diag2 match_bound

end Template3

namespace Template4

theorem bound : (Template.mk 4 0x14b420c62 0xa020022).Bound :=
  quadrangle_bound 0x14b420c62 0xa020022 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template4

namespace Template5

theorem bound : (Template.mk 4 0x14b421662 0xa020022).Bound :=
  quadrangle_bound 0x14b421662 0xa020022 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template5

namespace Template6

theorem bound : (Template.mk 4 0x285891c72 0x810832).Bound :=
  quadrangle_bound 0x285891c72 0x810832 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template6

namespace Template7

theorem bound : (Template.mk 4 0x2858b1872 0x810832).Bound :=
  quadrangle_bound 0x2858b1872 0x810832 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template7

namespace Template8

theorem bound : (Template.mk 4 0x2a5891872 0x810832).Bound :=
  quadrangle_bound 0x2a5891872 0x810832 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template8

namespace Template9

theorem bound : (Template.mk 4 0x2af810856 0x287000002).Bound :=
  quadrangle_bound 0x2af810856 0x287000002 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template9

namespace Template10

theorem bound : (Template.mk 4 0x1ad813e50 0x185000000).Bound :=
  quadrangle_bound 0x1ad813e50 0x185000000 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template10

namespace Template11

theorem bound : (Template.mk 4 0x2a7890876 0x27800822).Bound :=
  quadrangle_bound 0x2a7890876 0x27800822 b0 b1 b2 b3 A0 A1 A2 A3 D M0 M1 M2 M3
    cross0 cross1 cross2 cross3 diag0 diag1 diag2 diag3 det_eq pair0 pair1 pair2 pair3 match_bound

end Template11

theorem all_template_bounds : ∀ t ∈ templates, t.Bound := by
  unfold templates
  refine List.forall_mem_cons.mpr ⟨Template0.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template1.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template2.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template3.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template4.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template5.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template6.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template7.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template8.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template9.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template10.bound,?_⟩
  refine List.forall_mem_cons.mpr ⟨Template11.bound,?_⟩
  simp

end Maths.SixSpeciesClassification.CondensedReturns
