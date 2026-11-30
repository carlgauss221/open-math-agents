import Erdos1052Z11NearEighthSourceOrderCheck
import Erdos1052Z11NearSevenCatalogData

namespace OMA.Erdos1052Z11NearEighthSourceOrder

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearFourBinaryIndexCatalogs (nearSingleSophieFourBinaryIndexList)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 6500 in
private theorem eighth_source_list_checked : eighthSourceListCheck nearSevenPrimeList = true :=
  eighth_source_check_take_drop (n := 486) (by decide +kernel) (by decide +kernel)

/-- The simple-source eighth candidates matching a surviving binary order do not divide the seed. -/
theorem near_eighth_source_not_dvd {k d j : ℕ}
    (hk : k ∈ nearSingleSophieFourBinaryIndexList) (hd : d ∈ nearSevenPrimeList) (hj : j ≤ 11)
    (hwLo : 58922351164924629223 ≤ 2 * 11 ^ j * d - 1)
    (hwHi : 2 * 11 ^ j * d - 1 < 301 * 10 ^ 29)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * d - 1) - 1) :
    ¬ (2 * 11 ^ j * d - 1) ∣ 2 ^ (2 * k) + 1 :=
  source_not_dvd_of_check eighth_source_list_checked hk hd hj hwLo hwHi hOrder

/-- The mixed-source eighth candidates matching a surviving binary order do not divide the seed. -/
theorem near_eighth_mixed_not_dvd {b c k d f j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hk : k ∈ nearSingleSophieFourBinaryIndexList) (hd : d ∈ nearSevenPrimeList)
    (hf : f ∈ availableFactors b c) (hfHi : f ≤ 165030587263) (hj : j ≤ 2)
    (hwLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hwHi : 2 * 11 ^ j * (d * f) - 1 < 301 * 10 ^ 29)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ 2 ^ (2 * k) + 1 :=
  mixed_not_dvd_of_check eighth_source_list_checked hb hc hk hd hf hfHi hj hwLo hwHi hOrder

#print axioms near_eighth_source_not_dvd
#print axioms near_eighth_mixed_not_dvd

end OMA.Erdos1052Z11NearEighthSourceOrder
