import Erdos1052Z11PrefixSeedExclusionBelow3166NearPage0
import Erdos1052Z11PrefixSeedExclusionBelow3166NearPage1
import Erdos1052Z11PrefixSeedExclusionBelow3166NearPage2
import Erdos1052Z11PrefixSeedExclusionBelow3166NearPage3
import Erdos1052Z11PrefixSeedExclusionAt2894

namespace OMA.Erdos1052Z11PrefixSeedExclusionBelow3166

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11SeedIndexDataBelow3166 (elevenHalvesBelow3166 binaryHalvesBelow3166)
open OMA.Erdos1052Z11PrefixSeedExclusionAt2894
  (far_prefix_prime_not_dvd_binary_at_2894 near_prefix_prime_not_dvd_binary_at_2894)

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3500

private theorem far_checked : prefixTreeSeedCheckBelow3166 farNinePrimeTree = true := by
  decide +kernel

private theorem close_checked : ∀ p ∈ closePrimes, prefixSeedCellBelow3166 p = true := by
  decide +kernel

private theorem near_checked : prefixTreeSeedCheckBelow3166 nearNinePrimeTree = true :=
  branch_check_of_checks_below_3166 (size := 7150) (pivot := 52976280099104918601852716301048997)
    (branch_check_of_checks_below_3166 (size := 3575) (pivot := 155584290694644343131942246416383)
      (branch_check_of_checks_below_3166 (size := 1787) (pivot := 555744822012244173745307767807)
        near_part_1_checked near_part_2_checked)
      (branch_check_of_checks_below_3166 (size := 1788) (pivot := 3919552781254213051187031355534927)
        near_part_3_checked near_part_4_checked))
    (branch_check_of_checks_below_3166 (size := 3575) (pivot := 2759365161742270170970266233944408063)
      (branch_check_of_checks_below_3166 (size := 1787) (pivot := 439898402831351004766838391299663251)
        near_part_5_checked near_part_6_checked)
      (branch_check_of_checks_below_3166 (size := 1788) (pivot := 12820296468332833691689467445196020543)
        near_part_7_checked near_part_8_checked))

private theorem near_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    prefixSeedCellBelow3166 p = true :=
  hCat.elim (close_checked p) (List.all_eq_true.mp near_checked p)

theorem far_prefix_prime_not_dvd_eleven_below_3166 {p t : ℕ}
    (hCat : p ∈ farNinePrimeList) (ht : t ∈ elevenHalvesBelow3166) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 :=
  eleven_not_dvd_of_prefix_cell_below_3166 (List.all_eq_true.mp far_checked p hCat) ht hpPrime

theorem near_prefix_prime_not_dvd_eleven_below_3166 {p t : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (ht : t ∈ elevenHalvesBelow3166)
    (hpPrime : p.Prime) : ¬ p ∣ (1 + 11 ^ (2 * t)) / 122 :=
  eleven_not_dvd_of_prefix_cell_below_3166 (near_cell_of_catalog hCat) ht hpPrime

theorem far_prefix_prime_not_dvd_binary_below_3166 {p s : ℕ}
    (hCat : p ∈ farNinePrimeList) (hs : s ∈ binaryHalvesBelow3166) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases List.mem_append.mp hs with hPrior | hAdditional
  · exact far_prefix_prime_not_dvd_binary_at_2894 hCat hPrior hpPrime
  · exact additional_binary_not_dvd_of_prefix_cell_below_3166
      (List.all_eq_true.mp far_checked p hCat) hAdditional hpPrime

theorem near_prefix_prime_not_dvd_binary_below_3166 {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ binaryHalvesBelow3166) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases List.mem_append.mp hs with hPrior | hAdditional
  · exact near_prefix_prime_not_dvd_binary_at_2894 hCat hPrior hpPrime
  · exact additional_binary_not_dvd_of_prefix_cell_below_3166
      (near_cell_of_catalog hCat) hAdditional hpPrime

#print axioms far_prefix_prime_not_dvd_eleven_below_3166
#print axioms near_prefix_prime_not_dvd_eleven_below_3166
#print axioms far_prefix_prime_not_dvd_binary_below_3166
#print axioms near_prefix_prime_not_dvd_binary_below_3166

end OMA.Erdos1052Z11PrefixSeedExclusionBelow3166
