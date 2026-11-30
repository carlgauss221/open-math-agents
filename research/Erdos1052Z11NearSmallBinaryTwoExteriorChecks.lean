import Erdos1052Z11NearSmallBinaryTwoExteriorNumeric
import Erdos1052Z11NearNineResidueBuckets

namespace OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks

open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearNineResidueBuckets (near_nine_prime_mem_bucket)

/-- No small binary divisor at half-index 2557 is supported by two distinct earlier exteriors. -/
theorem near_small_binary_two_exterior_not_dvd {d f j : ℕ}
    (hd : d ∈ nearNinePrimeList) (hf : f ∈ nearNinePrimeList)
    (hNe : d ≠ f) (hj : j ≤ 4)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hxHi : 2 * 11 ^ j * (d * f) - 1 < 10 ^ 45)
    (hOrder : (4 * 2557) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ (2 : ℕ) ^ 5114 + 1 :=
  near_small_binary_two_exterior_not_dvd_of_check (fun _ hf => near_nine_prime_mem_bucket hf)
    near_two_exterior_checked hd hf hNe hj hxLo hxHi hOrder

#print axioms near_small_binary_two_exterior_not_dvd

end OMA.Erdos1052Z11NearSmallBinaryTwoExteriorChecks
