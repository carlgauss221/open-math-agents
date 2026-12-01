import Erdos1052Z11FarPrefixSeedsBelow2764
import Erdos1052Z11NearPrefixSeedsBelow2362
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixSeedsBelow2764

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2362 (near_prefix_prime_not_dvd_binary_below_2362)
open OMA.Erdos1052Z11ElevenPrefixAt2362 (near_prefix_prime_not_dvd_eleven_at_2362)
open private prefixSeedCell binary_index_mem_cases eleven_not_dvd_of_cell
  additional_binary_not_dvd_of_cell from Erdos1052Z11FarPrefixSeedsBelow2764
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 16000

private def prefixSeedTreeCheck : CoreTree → Bool
  | .leaf values => values.all prefixSeedCell
  | .branch _ _ left right => prefixSeedTreeCheck left && prefixSeedTreeCheck right

private theorem seed_cell_of_tree {tree : CoreTree} (hCheck : prefixSeedTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : prefixSeedCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem checked_prefix_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixSeedTreeCheck left = true) (hRight : prefixSeedTreeCheck right = true) :
    prefixSeedTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem near_part_1_checked : prefixSeedTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem near_part_2_checked : prefixSeedTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem near_part_3_checked : prefixSeedTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem near_part_4_checked : prefixSeedTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem near_part_5_checked : prefixSeedTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem near_part_6_checked : prefixSeedTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem near_part_7_checked : prefixSeedTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem near_part_8_checked : prefixSeedTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem near_tree_checked : prefixSeedTreeCheck nearNinePrimeTree = true :=
  @checked_prefix_branch 7150 52976280099104918601852716301048997 _ _
    (@checked_prefix_branch 3575 155584290694644343131942246416383 _ _
      (@checked_prefix_branch 1787 555744822012244173745307767807 _ _
        near_part_1_checked
        near_part_2_checked)
      (@checked_prefix_branch 1788 3919552781254213051187031355534927 _ _
        near_part_3_checked
        near_part_4_checked))
    (@checked_prefix_branch 3575 2759365161742270170970266233944408063 _ _
      (@checked_prefix_branch 1787 439898402831351004766838391299663251 _ _
        near_part_5_checked
        near_part_6_checked)
      (@checked_prefix_branch 1788 12820296468332833691689467445196020543 _ _
        near_part_7_checked
        near_part_8_checked))

private theorem close_primes_checked : ∀ p ∈ closePrimes, prefixSeedCell p = true := by
  decide +kernel

private theorem seed_cell_of_catalog {p : ℕ} (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) :
    prefixSeedCell p = true :=
  hCat.elim (close_primes_checked p) (seed_cell_of_tree near_tree_checked)

/-- The viable normalized eleven seeds have no divisor in the near prefix. -/
theorem near_prefix_prime_not_dvd_eleven_below_2764 {e p : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (he : e = 2362 ∨ e = 2446 ∨ e = 2458 ∨ e = 2558) :
    ¬ p ∣ (1 + 11 ^ e) / 122 := by
  rcases he with rfl | he
  · exact near_prefix_prime_not_dvd_eleven_at_2362 hCat
  · exact eleven_not_dvd_of_cell (seed_cell_of_catalog hCat) he

/-- A prime in the near prefix avoids the normalized binary seed at each allowed half-index. -/
theorem near_prefix_prime_not_dvd_binary_below_2764 {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ binaryHalvesThrough2558) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases binary_index_mem_cases hs with hOld | hAdditional
  · exact near_prefix_prime_not_dvd_binary_below_2362 hCat hOld hpPrime
  · exact additional_binary_not_dvd_of_cell (seed_cell_of_catalog hCat) hAdditional hpPrime

#print axioms near_prefix_prime_not_dvd_eleven_below_2764
#print axioms near_prefix_prime_not_dvd_binary_below_2764

end OMA.Erdos1052Z11NearPrefixSeedsBelow2764
