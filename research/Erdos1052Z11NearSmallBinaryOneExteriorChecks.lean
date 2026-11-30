import Erdos1052Z11NearNineResidueBuckets
import Erdos1052Z11NearSmallBinaryOneExteriorArithmetic

namespace OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearNineResidueBuckets (near_nine_prime_mem_bucket)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8500000 in
set_option exponentiation.threshold 5200 in
private theorem one_exterior_checked : oneExteriorCheck nearSmallBinaryTwoFreeMultipliers = true :=
  one_exterior_check_take_drop (n := 46)
    (one_exterior_check_take_drop (n := 23) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)

/-- A single exterior factor and at most two available factors cannot give
a divisor of the binary seed at half-index 2557 in the given window. -/
theorem near_small_binary_one_exterior_not_dvd {b c d j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ nearNinePrimeList)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 2) (hj : j ≤ 23)
    (hxLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1)
    (hxHi : 2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1 < 10 ^ 45)
    (hOrder : (4 * 2557) ∣ (2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * ∏ f ∈ F, f) - 1) ∣ 2 ^ 5114 + 1 :=
  not_dvd_of_one_exterior_check one_exterior_checked (two_free_multiplier_mem hb hc hF hCard)
    (near_nine_prime_mem_bucket hd) ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 d hd).1
    hj hxLo hxHi hOrder

#print axioms near_small_binary_one_exterior_not_dvd

end OMA.Erdos1052Z11NearSmallBinaryOneExteriorChecks
