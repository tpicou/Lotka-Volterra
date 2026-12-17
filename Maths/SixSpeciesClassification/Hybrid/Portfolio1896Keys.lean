import Maths.SixSpeciesClassification.Hybrid.WallInput
import Maths.SixSpeciesClassification.CertificateOrbits

/-! Signed off-diagonal deletions of point 1896. Each row contains the
original masks, masks in host coordinates, and both permutations.
The host requirement is supplied by the separate section theorem. -/
namespace Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1896Keys
open Maths.Counterexample
open CondensedFacetTransport (Realizes signed)
open CertificateOrbits (keyScore score_of_realizes)
open Points (Key representative)

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

def host : Key := (0x3edc61a04,0x348001a00)

def rows : List OptionalPilot.Row :=
  [⟨(0x762908420,0x700100420),0x3c8c21804,0x348001800,![1,4,0,2,3,5],![2,0,3,4,1,5]⟩,
      ⟨(0x662928420,0x602008020),0x3a8c21804,0x308001800,![1,0,4,3,2,5],![1,0,4,3,2,5]⟩,
      ⟨(0x6e2928420,0x682008020),0x3e8c21804,0x348001800,![1,0,4,3,2,5],![1,0,4,3,2,5]⟩,
      ⟨(0x66290a420,0x602008020),0x389c21804,0x308001800,![1,0,4,3,2,5],![1,0,4,3,2,5]⟩,
      ⟨(0x6e290a420,0x682008020),0x3c9c21804,0x348001800,![1,0,4,3,2,5],![1,0,4,3,2,5]⟩,
      ⟨(0x662918420,0x602008020),0x38cc21804,0x308001800,![1,0,4,3,2,5],![1,0,4,3,2,5]⟩,
      ⟨(0x6e2918420,0x682008020),0x3ccc21804,0x348001800,![1,0,4,3,2,5],![1,0,4,3,2,5]⟩,
      ⟨(0x666908420,0x600100420),0x388c61804,0x308001800,![1,4,0,2,3,5],![2,0,3,4,1,5]⟩,
      ⟨(0x766908420,0x700100420),0x3c8c61804,0x348001800,![1,4,0,2,3,5],![2,0,3,4,1,5]⟩,
      ⟨(0x3668b0220,0x304080020),0x3a9c21804,0x308001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x3e68b0220,0x384080020),0x3e9c21804,0x348001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x6668b0220,0x600090020),0x3a8c61804,0x308001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x6e68b0220,0x680090020),0x3e8c61804,0x348001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x36c8b0220,0x304080020),0x3acc21804,0x308001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x3ec8b0220,0x384080020),0x3ecc21804,0x348001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x34e8b0220,0x304080020),0x38dc21804,0x308001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x3ce8b0220,0x384080020),0x3cdc21804,0x348001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x3ee8b0220,0x384080020),0x3edc21804,0x348001800,![1,0,3,2,4,5],![1,0,3,2,4,5]⟩,
      ⟨(0x7218b0210,0x6000b0010),0x388c21a04,0x308001a00,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x7a18b0210,0x6800b0010),0x3c8c21a04,0x348001a00,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x6a4870c08,0x600050c00),0x3a8c21a04,0x308001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e4870c08,0x640050c00),0x3e8c21a04,0x348001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x7238b0210,0x6000b0010),0x388c61a04,0x308001a00,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x4e64b0220,0x220b0020),0x2c8c61a04,0x248001a00,![4,0,1,2,5,3],![1,2,3,5,0,4]⟩,
      ⟨(0x7a38b0210,0x6800b0010),0x3c8c61a04,0x348001a00,![4,0,1,2,3,5],![1,2,3,4,0,5]⟩,
      ⟨(0x6a5870c08,0x600050c00),0x3a8c61a04,0x308001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x4e5870c08,0x440050c00),0x2e8c61a04,0x248001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e5870c08,0x640050c00),0x3e8c61a04,0x348001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x78d4b0210,0x10c080010),0x3adc21804,0x308001800,![1,0,3,2,5,4],![1,0,3,2,5,4]⟩,
      ⟨(0x4e5470a08,0x21070800),0x2ccc61a04,0x248001a00,![0,4,1,2,5,3],![0,2,3,5,1,4]⟩,
      ⟨(0x666898220,0x600090020),0x38cc61804,0x308001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x4e6898220,0x480090020),0x2ccc61804,0x248001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x6e6898220,0x680090020),0x3ccc61804,0x348001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x56ad22120,0x500402020),0x3acc61804,0x308001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x4ead22120,0x480402020),0x2ecc61804,0x248001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x5ead22120,0x580402020),0x3ecc61804,0x348001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x666892220,0x600090020),0x389c61804,0x308001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x6e6892220,0x680090020),0x3c9c61804,0x348001800,![1,0,4,2,3,5],![1,0,3,4,2,5]⟩,
      ⟨(0x56aca2120,0x500402020),0x3a9c61804,0x308001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x5eaca2120,0x580402020),0x3e9c61804,0x348001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x56a5a2120,0x500402020),0x38dc61804,0x308001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x4ea5a2120,0x480402020),0x2cdc61804,0x248001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x5ea5a2120,0x580402020),0x3cdc61804,0x348001800,![1,0,2,4,3,5],![1,0,2,4,3,5]⟩,
      ⟨(0x3eeca2120,0x388002020),0x3edc61804,0x348001800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x6a5858c08,0x600050c00),0x38cc61a04,0x308001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e5858c08,0x640050c00),0x3ccc61a04,0x348001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x4e9d21c04,0x440401c00),0x2ecc61a04,0x248001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5a9d21c04,0x500401c00),0x3acc61a04,0x308001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5e9d21c04,0x540401c00),0x3ecc61a04,0x348001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x6a5851c08,0x600050c00),0x389c61a04,0x308001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x4e5470848,0x21070800),0x2c9c61a04,0x248001a00,![0,4,1,2,5,3],![0,2,3,5,1,4]⟩,
      ⟨(0x6e5851c08,0x640050c00),0x3c9c61a04,0x348001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x5a9c61c04,0x500401c00),0x3a9c61a04,0x308001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x4e9c61c04,0x440401c00),0x2e9c61a04,0x248001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5e9c61c04,0x540401c00),0x3e9c61a04,0x348001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x78dc92110,0x20c002010),0x3adc61804,0x308001800,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩,
      ⟨(0x78bc92110,0x20a002010),0x2edc61804,0x248001800,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩,
      ⟨(0x6a4851c08,0x600050c00),0x389c21a04,0x308001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6e4851c08,0x640050c00),0x3c9c21a04,0x348001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x6a1918a10,0x601008a00),0x38cc21a04,0x308001a00,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x6e1918a10,0x641008a00),0x3ccc21a04,0x348001a00,![0,1,4,3,2,5],![0,1,4,3,2,5]⟩,
      ⟨(0x3a9c21a04,0x308001a00),0x3a9c21a04,0x308001a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3e9c21a04,0x348001a00),0x3e9c21a04,0x348001a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x3ac870908,0x304040900),0x3acc21a04,0x308001a00,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x3ec870908,0x344040900),0x3ecc21a04,0x348001a00,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x38d870908,0x304040900),0x38dc21a04,0x308001a00,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x3cd870908,0x344040900),0x3cdc21a04,0x348001a00,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x3ed870908,0x344040900),0x3edc21a04,0x348001a00,![0,1,3,2,4,5],![0,1,3,2,4,5]⟩,
      ⟨(0x74e470508,0x10c040500),0x3adc21a04,0x308001a00,![0,1,3,2,5,4],![0,1,3,2,5,4]⟩,
      ⟨(0x4e9561c04,0x440401c00),0x2cdc61a04,0x248001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5a9561c04,0x500401c00),0x38dc61a04,0x308001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x5e9561c04,0x540401c00),0x3cdc61a04,0x348001a00,![0,1,2,4,3,5],![0,1,2,4,3,5]⟩,
      ⟨(0x3edc61a04,0x348001a00),0x3edc61a04,0x348001a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x74ec51604,0x20c001600),0x3adc61a04,0x308001a00,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x74bc51604,0x209001600),0x2edc61a04,0x248001a00,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩,
      ⟨(0x2cec22120,0x288002020),0x2cdc21804,0x248001800,![1,0,2,3,4,5],![1,0,2,3,4,5]⟩,
      ⟨(0x78bc12110,0x20a002010),0x2edc21804,0x248001800,![1,0,2,3,5,4],![1,0,2,3,5,4]⟩,
      ⟨(0x4e4851c08,0x440050c00),0x2c9c21a04,0x248001a00,![0,1,4,2,3,5],![0,1,3,4,2,5]⟩,
      ⟨(0x2e9c21a04,0x248001a00),0x2e9c21a04,0x248001a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x2cdc21a04,0x248001a00),0x2cdc21a04,0x248001a00,![0,1,2,3,4,5],![0,1,2,3,4,5]⟩,
      ⟨(0x74bc11604,0x209001600),0x2edc21a04,0x248001a00,![0,1,2,3,5,4],![0,1,2,3,5,4]⟩]

def keys : List Key := rows.map OptionalPilot.Row.key

def cohort : List Key :=
  [(0x762908420,0x700100420), (0x662928420,0x602008020), (0x6e2928420,0x682008020),
      (0x66290a420,0x602008020), (0x6e290a420,0x682008020), (0x662918420,0x602008020),
      (0x6e2918420,0x682008020), (0x666908420,0x600100420), (0x766908420,0x700100420),
      (0x3668b0220,0x304080020), (0x3e68b0220,0x384080020), (0x6668b0220,0x600090020),
      (0x6e68b0220,0x680090020), (0x36c8b0220,0x304080020), (0x3ec8b0220,0x384080020),
      (0x34e8b0220,0x304080020), (0x3ce8b0220,0x384080020), (0x3ee8b0220,0x384080020),
      (0x7218b0210,0x6000b0010), (0x7a18b0210,0x6800b0010), (0x6a4870c08,0x600050c00),
      (0x6e4870c08,0x640050c00), (0x7238b0210,0x6000b0010), (0x7a38b0210,0x6800b0010),
      (0x6a5870c08,0x600050c00), (0x6e5870c08,0x640050c00), (0x78d4b0210,0x10c080010),
      (0x666898220,0x600090020), (0x6e6898220,0x680090020), (0x56ad22120,0x500402020),
      (0x5ead22120,0x580402020), (0x666892220,0x600090020), (0x6e6892220,0x680090020),
      (0x56aca2120,0x500402020), (0x5eaca2120,0x580402020), (0x56a5a2120,0x500402020),
      (0x5ea5a2120,0x580402020), (0x3eeca2120,0x388002020), (0x6a5858c08,0x600050c00),
      (0x6e5858c08,0x640050c00), (0x5a9d21c04,0x500401c00), (0x5e9d21c04,0x540401c00),
      (0x6a5851c08,0x600050c00), (0x6e5851c08,0x640050c00), (0x5a9c61c04,0x500401c00),
      (0x5e9c61c04,0x540401c00), (0x78dc92110,0x20c002010), (0x6a4851c08,0x600050c00),
      (0x6e4851c08,0x640050c00), (0x6a1918a10,0x601008a00), (0x6e1918a10,0x641008a00),
      (0x3a9c21a04,0x308001a00), (0x3e9c21a04,0x348001a00), (0x3ac870908,0x304040900),
      (0x3ec870908,0x344040900), (0x38d870908,0x304040900), (0x3cd870908,0x344040900),
      (0x3ed870908,0x344040900), (0x74e470508,0x10c040500), (0x5a9561c04,0x500401c00),
      (0x5e9561c04,0x540401c00), (0x3edc61a04,0x348001a00), (0x74ec51604,0x20c001600)]

def extra : List Key :=
  [(0x4e64b0220,0x220b0020), (0x4e5870c08,0x440050c00), (0x4e5470a08,0x21070800),
      (0x4e6898220,0x480090020), (0x4ead22120,0x480402020), (0x4ea5a2120,0x480402020),
      (0x4e9d21c04,0x440401c00), (0x4e5470848,0x21070800), (0x4e9c61c04,0x440401c00),
      (0x78bc92110,0x20a002010), (0x4e9561c04,0x440401c00), (0x74bc51604,0x209001600),
      (0x2cec22120,0x288002020), (0x78bc12110,0x20a002010), (0x4e4851c08,0x440050c00),
      (0x2e9c21a04,0x248001a00), (0x2cdc21a04,0x248001a00), (0x74bc11604,0x209001600)]

theorem aligned :
    host = representative 1896 ∧
    keys = [representative 573, representative 575, representative 577, representative 585,
      representative 587, representative 589, representative 592, representative 596,
      representative 599, representative 601, representative 603, representative 605,
      representative 607, representative 613, representative 615, representative 627,
      representative 629, representative 632, representative 636, representative 637,
      representative 638, representative 639, representative 667, representative 669,
      representative 670, representative 671, representative 672, representative 673,
      representative 741, representative 943, representative 1052, representative 1055,
      representative 1056, representative 1058, representative 1060, representative 1061,
      representative 1066, representative 1068, representative 1072, representative 1074,
      representative 1079, representative 1081, representative 1082, representative 1084,
      representative 1092, representative 1093, representative 1094, representative 1095,
      representative 1096, representative 1098, representative 1099, representative 1100,
      representative 1101, representative 1102, representative 1103, representative 1108,
      representative 1111, representative 1659, representative 1660, representative 1661,
      representative 1662, representative 1668, representative 1669, representative 1671,
      representative 1672, representative 1673, representative 1674, representative 1676,
      representative 1722, representative 1760, representative 1894, representative 1895,
      representative 1896, representative 1899, representative 1900, representative 2082,
      representative 2085, representative 2154, representative 2155, representative 2156,
      representative 2157] ∧
    cohort = [representative 573, representative 575, representative 577, representative 585,
      representative 587, representative 589, representative 592, representative 596,
      representative 599, representative 601, representative 603, representative 605,
      representative 607, representative 613, representative 615, representative 627,
      representative 629, representative 632, representative 636, representative 637,
      representative 638, representative 639, representative 667, representative 670,
      representative 671, representative 673, representative 741, representative 1052,
      representative 1056, representative 1058, representative 1061, representative 1066,
      representative 1068, representative 1072, representative 1074, representative 1079,
      representative 1082, representative 1084, representative 1092, representative 1093,
      representative 1095, representative 1096, representative 1098, representative 1100,
      representative 1101, representative 1103, representative 1108, representative 1659,
      representative 1660, representative 1661, representative 1662, representative 1668,
      representative 1669, representative 1671, representative 1672, representative 1673,
      representative 1674, representative 1676, representative 1722, representative 1894,
      representative 1895, representative 1896, representative 1899] ∧
    extra = [representative 669, representative 672, representative 943, representative 1055,
      representative 1060, representative 1081, representative 1094, representative 1099,
      representative 1102, representative 1111, representative 1760, representative 1900,
      representative 2082, representative 2085, representative 2154, representative 2155,
      representative 2156, representative 2157] := by decide +kernel

theorem checked : keys.length = 81 ∧ keys.Nodup := by decide +kernel

theorem host_in : host ∈ cohort := by decide +kernel

theorem split_keys : ∀ k ∈ keys, k ∈ cohort ∨ k ∈ extra := by decide +kernel

theorem cohort_in : ∀ k ∈ cohort, k ∈ keys := by decide +kernel

theorem extra_in : ∀ k ∈ extra, k ∈ keys := by decide +kernel

theorem cohort_checked : cohort.length = 63 ∧ cohort.Nodup ∧
    ∀ k ∈ cohort, k ∈ CertificateOrbits.keys := by decide +kernel

theorem extra_checked : extra.length = 18 ∧ extra.Nodup ∧
    ∀ k ∈ extra, k ∉ CertificateOrbits.keys := by decide +kernel

theorem assignments : rows.all (WeakInventory.checked host.1 host.2) = true := by
  decide +kernel

theorem cycles : GraphDecision.cycleAccepts (signed host.1 host.2) = true := by
  decide +kernel

theorem scores_distinct : (keys.map keyScore).Nodup := by decide +kernel

theorem orbit_unique (B : Interaction) (k : Key) (hk : k ∈ keys)
    (l : Key) (hl : l ∈ keys)
    (a : ∃ σ, Realizes k.1 k.2 (relabel σ B))
    (b : ∃ τ, Realizes l.1 l.2 (relabel τ B)) : k = l := by
  obtain ⟨σ,hσ⟩ := a
  obtain ⟨τ,hτ⟩ := b
  exact (List.nodup_map_iff_inj_on checked.2).mp scores_distinct k hk l hl
    ((score_of_realizes B k σ hσ).trans (score_of_realizes B l τ hτ).symm)

theorem distinct_orbits :
    keys.length = 81 ∧ keys.Nodup ∧
    (∀ k ∈ keys, ∃ B : Interaction, Realizes k.1 k.2 B) ∧
    ∀ (B : Interaction) (k : Key), k ∈ keys → ∀ l ∈ keys,
      (∃ σ, Realizes k.1 k.2 (relabel σ B)) →
      (∃ τ, Realizes l.1 l.2 (relabel τ B)) → k = l :=
  ⟨checked.1,checked.2,fun k _ => CertificateOrbits.representative k,orbit_unique⟩

/-- Use the optional host theorem on the relabeled realization. -/
theorem resolved_of_required (supplied : WallInput.Required host) : Extra.Resolves keys := by
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  have ok := List.all_eq_true.mp assignments w hw
  intro B signs
  simp only [WeakInventory.checked, Optional.assigned, Bool.and_eq_true, decide_eq_true_eq,
    Optional.fits_iff] at ok
  obtain ⟨⟨⟨left,right⟩,alignedSigns⟩,sub⟩ := ok
  let σ : Equiv.Perm (Fin 6) := ⟨w.back,w.forward,right,left⟩
  apply (HKS.common_relabel_iff σ B).mp
  apply WallInput.of_subpattern (k := host) sub cycles supplied
  intro i j
  rw [alignedSigns i j]
  exact signs (w.back i) (w.back j)

open Lean Elab Command in
run_cmd do
  for decl in #[``aligned, ``checked, ``host_in, ``split_keys, ``cohort_in, ``extra_in, ``cohort_checked, ``extra_checked, ``assignments, ``cycles, ``scores_distinct, ``orbit_unique, ``distinct_orbits, ``resolved_of_required] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo s!"AUDIT {decl}: [{String.intercalate ", " (axs.toList.map toString)}]"

end Maths.SixSpeciesClassification.Hybrid.Coverage.Portfolio1896Keys
