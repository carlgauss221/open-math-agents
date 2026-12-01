import Erdos1052Z11PrefixSeedExclusionAt2894NearPage0
import Erdos1052Z11PrefixSeedExclusionAt2894NearPage1
import Erdos1052Z11PrefixSeedExclusionAt2894NearPage2
import Erdos1052Z11PrefixSeedExclusionAt2894NearPage3
import Erdos1052Z11SeedIndexDataAt2894

namespace OMA.Erdos1052Z11PrefixSeedExclusionAt2894

open OMA.Erdos1052Z11CompositeSeedBlocksAt2894 (binaryHalvesAt2894)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11EarlyFarSeedPrefixExclusion (early_far_prime_not_dvd_binary)
open OMA.Erdos1052Z11EarlyNearSeedPrefixExclusion (early_near_prime_not_dvd_binary)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764 (far_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764 (near_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open private earlyBinaryIndices early_binary_indices_eq from Erdos1052Z11EarlyNearSeedPrefixExclusion

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 18000

private theorem binary_half_cases {s : ℕ} (hs : s ∈ binaryHalvesAt2894) :
    s ∈ binaryHalvesThrough2558 ∨ s ∈ earlyBinaryIndices ∨ s ∈ additionalBinaryHalvesAt2894 :=
  (by decide +kernel : ∀ k ∈ binaryHalvesAt2894,
    k ∈ binaryHalvesThrough2558 ∨ k ∈ earlyBinaryIndices ∨ k ∈ additionalBinaryHalvesAt2894) s hs

private theorem far_tree_checked : prefixTreeSeedCheck farNinePrimeTree = true := by
  decide +kernel

private theorem near_tree_checked : prefixTreeSeedCheck nearNinePrimeTree = true :=
  branch_check_of_checks (size := 7150) (pivot := 52976280099104918601852716301048997)
    (branch_check_of_checks (size := 3575) (pivot := 155584290694644343131942246416383)
      (branch_check_of_checks (size := 1787) (pivot := 555744822012244173745307767807)
        near_part_1_checked near_part_2_checked)
      (branch_check_of_checks (size := 1788) (pivot := 3919552781254213051187031355534927)
        near_part_3_checked near_part_4_checked))
    (branch_check_of_checks (size := 3575) (pivot := 2759365161742270170970266233944408063)
      (branch_check_of_checks (size := 1787) (pivot := 439898402831351004766838391299663251)
        near_part_5_checked near_part_6_checked)
      (branch_check_of_checks (size := 1788) (pivot := 12820296468332833691689467445196020543)
        near_part_7_checked near_part_8_checked))

private theorem close_primes_checked : ∀ p ∈ closePrimes, prefixSeedCell p = true := by
  decide +kernel

private theorem near_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    prefixSeedCell p = true :=
  hCat.elim (close_primes_checked p) (cell_of_tree_check near_tree_checked)

/-- No far prefix prime divides the normalized binary seed at any allowed half-index. -/
theorem far_prefix_prime_not_dvd_binary_at_2894 {p s : ℕ}
    (hCat : p ∈ farNinePrimeList) (hs : s ∈ binaryHalvesAt2894) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases binary_half_cases hs with hOld | hEarly | hNew
  · exact far_prefix_prime_not_dvd_binary_below_2764 hCat hOld hpPrime
  · exact early_far_prime_not_dvd_binary hCat
      (early_binary_indices_eq ▸ List.mem_toFinset.mpr hEarly) hpPrime
  · exact additional_binary_not_dvd_of_cell (cell_of_tree_check far_tree_checked hCat) hNew hpPrime

/-- The near prefix and the close prime avoid the same normalized binary seeds. -/
theorem near_prefix_prime_not_dvd_binary_at_2894 {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ binaryHalvesAt2894) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases binary_half_cases hs with hOld | hEarly | hNew
  · exact near_prefix_prime_not_dvd_binary_below_2764 hCat hOld hpPrime
  · exact early_near_prime_not_dvd_binary hCat
      (early_binary_indices_eq ▸ List.mem_toFinset.mpr hEarly) hpPrime
  · exact additional_binary_not_dvd_of_cell (near_cell_of_catalog hCat) hNew hpPrime

theorem far_prefix_prime_not_dvd_eleven_at_2894 {p : ℕ}
    (hCat : p ∈ farNinePrimeList) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ 2894) / 122 :=
  eleven_not_dvd_of_cell (cell_of_tree_check far_tree_checked hCat) hpPrime

theorem near_prefix_prime_not_dvd_eleven_at_2894 {p : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ 2894) / 122 :=
  eleven_not_dvd_of_cell (near_cell_of_catalog hCat) hpPrime

#print axioms far_prefix_prime_not_dvd_binary_at_2894
#print axioms near_prefix_prime_not_dvd_binary_at_2894
#print axioms far_prefix_prime_not_dvd_eleven_at_2894
#print axioms near_prefix_prime_not_dvd_eleven_at_2894

end OMA.Erdos1052Z11PrefixSeedExclusionAt2894
