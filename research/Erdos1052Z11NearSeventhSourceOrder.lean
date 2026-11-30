import Erdos1052Z11NearSeventhSourceOrderPage01
import Erdos1052Z11NearSeventhSourceOrderPage02
import Erdos1052Z11NearSeventhSourceOrderPage03
import Erdos1052Z11NearSeventhSourceOrderPage04
import Erdos1052Z11NearSeventhSourceOrderPage05
import Erdos1052Z11NearSeventhSourceOrderPage06
import Erdos1052Z11NearSeventhSourceOrderPage07
import Erdos1052Z11NearSeventhSourceOrderPage08
import Erdos1052Z11NearSeventhSourceOrderPage09
import Erdos1052Z11NearSeventhSourceOrderPage10
import Erdos1052Z11NearSeventhSourceOrderPage11

namespace OMA.Erdos1052Z11NearSeventhSourceOrder

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeList)
open OMA.Erdos1052Z11NearSevenBinaryIndexCatalogs (nearSingleSophieSevenBinaryIndexList)

private theorem seventh_source_list_checked : seventhSourceListCheck nearSixPrimeList = true := by
  have h640 := source_list_checked_640
  have h576 : seventhSourceListCheck (nearSixPrimeList.drop 576) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_576
      (by simpa only [List.drop_drop] using h640)
  have h512 : seventhSourceListCheck (nearSixPrimeList.drop 512) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_512
      (by simpa only [List.drop_drop] using h576)
  have h448 : seventhSourceListCheck (nearSixPrimeList.drop 448) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_448
      (by simpa only [List.drop_drop] using h512)
  have h384 : seventhSourceListCheck (nearSixPrimeList.drop 384) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_384
      (by simpa only [List.drop_drop] using h448)
  have h320 : seventhSourceListCheck (nearSixPrimeList.drop 320) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_320
      (by simpa only [List.drop_drop] using h384)
  have h256 : seventhSourceListCheck (nearSixPrimeList.drop 256) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_256
      (by simpa only [List.drop_drop] using h320)
  have h192 : seventhSourceListCheck (nearSixPrimeList.drop 192) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_192
      (by simpa only [List.drop_drop] using h256)
  have h128 : seventhSourceListCheck (nearSixPrimeList.drop 128) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_128
      (by simpa only [List.drop_drop] using h192)
  have h64 : seventhSourceListCheck (nearSixPrimeList.drop 64) = true :=
    seventh_source_check_take_drop (n := 64) source_list_checked_64
      (by simpa only [List.drop_drop] using h128)
  exact seventh_source_check_take_drop source_list_checked_0 h64

/-- The simple-source seventh candidates matching a surviving binary order do not divide the seed. -/
theorem near_seventh_source_not_dvd {k d j : ℕ}
    (hk : k ∈ nearSingleSophieSevenBinaryIndexList) (hd : d ∈ nearSixPrimeList) (hj : j ≤ 9)
    (hvLo : 58922351164924629223 ≤ 2 * 11 ^ j * d - 1)
    (hvHi : 2 * 11 ^ j * d - 1 < 1191 * 10 ^ 27)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * d - 1) - 1) :
    ¬ (2 * 11 ^ j * d - 1) ∣ 2 ^ (2 * k) + 1 :=
  source_not_dvd_of_check seventh_source_list_checked hk hd hj hvLo hvHi hOrder

/-- The mixed-source seventh candidates matching a surviving binary order do not divide the seed. -/
theorem near_seventh_mixed_not_dvd {b c k d f j : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hk : k ∈ nearSingleSophieSevenBinaryIndexList) (hd : d ∈ nearSixPrimeList)
    (hf : f ∈ availableFactors b c) (hfHi : f ≤ 3429742051) (hj : j ≤ 1)
    (hvLo : 58922351164924629223 ≤ 2 * 11 ^ j * (d * f) - 1)
    (hvHi : 2 * 11 ^ j * (d * f) - 1 < 1191 * 10 ^ 27)
    (hOrder : (4 * k) ∣ (2 * 11 ^ j * (d * f) - 1) - 1) :
    ¬ (2 * 11 ^ j * (d * f) - 1) ∣ 2 ^ (2 * k) + 1 :=
  mixed_not_dvd_of_check seventh_source_list_checked hb hc hk hd hf hfHi hj hvLo hvHi hOrder

#print axioms near_seventh_source_not_dvd
#print axioms near_seventh_mixed_not_dvd

end OMA.Erdos1052Z11NearSeventhSourceOrder
