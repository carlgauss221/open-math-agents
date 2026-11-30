import Erdos1052Z11FarEighthCatalogBase
import Erdos1052Z11FarEighthCoreChecks

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farEighthPrimeList)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (far_prime_shape_candidate_mem)

/-- A prime with a core-supported successor in the eighth window occurs in the common catalog. -/
theorem far_eighth_core_candidate_mem {b w M a j : ℕ} (hb : b ∈ partners)
    (hpPrime : w.Prime) (hpLo : 58922351164924629223 ≤ w) (hpHi : w < 11 * 10 ^ 27)
    (ha : 1 ≤ a) (hj : j ≤ 26) (hM : M ∈ farLateCoreMultiplierList b)
    (hShape : w + 1 = 2 ^ a * 11 ^ j * M) :
    w ∈ farEighthPrimeList :=
  far_eighth_core_generated_mem (far_late_multiplier_mem_union hb hM)
    (far_prime_shape_candidate_mem hpPrime hpLo hpHi (by decide +kernel) ha hj hShape)

end OMA.Erdos1052Z11FarEighthPrimeCatalog
