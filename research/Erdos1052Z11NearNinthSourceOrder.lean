import Erdos1052Z11NearNinthSourceOrderCheck
import Erdos1052Z11NearEightCatalogData

namespace OMA.Erdos1052Z11NearNinthSourceOrder

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearFourBinaryIndexCatalogs (nearSingleSophieFourBinaryIndexList)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 6500 in
private theorem ninth_source_list_checked : ninthSourceListCheck nearEightPrimeList = true :=
  ninth_source_check_take_drop (n := 726)
    (ninth_source_check_take_drop (n := 363) (by decide +kernel) (by decide +kernel))
    (ninth_source_check_take_drop (n := 363) (by decide +kernel) (by decide +kernel))

/-- The simple-source ninth candidates matching a surviving binary order do not divide the seed. -/
theorem near_ninth_source_not_dvd {k d j : ℕ}
    (hk : k ∈ nearSingleSophieFourBinaryIndexList) (hd : d ∈ nearEightPrimeList) (hj : j ≤ 17)
    (hzLo : 58922351164924629223 ≤ 2 * 11 ^ j * d - 1)
    (hzHi : 2 * 11 ^ j * d - 1 < 5 * 10 ^ 37 + 15)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * d - 1) - 1) :
    ¬ (2 * 11 ^ j * d - 1) ∣ 2 ^ (2 * k) + 1 :=
  source_not_dvd_of_check ninth_source_list_checked hk hd hj hzLo hzHi hOrder

/-- The mixed-source ninth candidates matching a surviving binary order do not divide the seed. -/
theorem near_ninth_mixed_not_dvd {b c k d f j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hk : k ∈ nearSingleSophieFourBinaryIndexList) (hd : d ∈ nearEightPrimeList)
    (hf : f ∈ availableFactors b c) (hfHi : f ≤ b) (hj : j ≤ 8)
    (hzLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hzHi : 2 * 11 ^ j * (d * f) - 1 < 5 * 10 ^ 37 + 15)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ 2 ^ (2 * k) + 1 :=
  mixed_not_dvd_of_check ninth_source_list_checked hb hc hk hd hf hfHi hj hzLo hzHi hOrder

#print axioms near_ninth_source_not_dvd
#print axioms near_ninth_mixed_not_dvd

end OMA.Erdos1052Z11NearNinthSourceOrder
