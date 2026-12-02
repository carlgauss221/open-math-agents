import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11ElevenGcdResidueCheck
import Erdos1052Z11ElevenIndexWheelProduct
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11UniformElevenSeedPrefixChecks

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData
  (nearNinePrimeTree nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (elevenGcdResidueCheck eleven_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11ElevenIndexWheelProduct
  (elevenHalfIndexWheelProduct eleven_half_index_wheel_product_odd eleven_half_index_dvd_wheel_product)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def prefixPrimeCheck : ℕ → Bool := elevenGcdResidueCheck elevenHalfIndexWheelProduct

private theorem not_dvd_of_checked_prime {p e : ℕ} (hpPrime : p.Prime) (hpLo : 122 < p)
    (he4 : e % 4 = 2) (htLo : 191 ≤ e / 2) (htHi : e / 2 ≤ 62317)
    (ht : (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2)
    (hCheck : prefixPrimeCheck p = true) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
  obtain ⟨htOdd, htDvd⟩ := eleven_half_index_dvd_wheel_product htLo htHi ht
  have hNo := eleven_seed_not_dvd_of_gcd_residue_check hpPrime hpLo
    eleven_half_index_wheel_product_odd htOdd htDvd hCheck
  rw [show 2 * (e / 2) = e by omega] at hNo
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  exact fun h => hNo (h.trans (Nat.div_dvd_of_dvd h122))

private theorem far_prefix_checked : farNinePrimeList.all prefixPrimeCheck = true := by
  decide +kernel

/-- The far catalog avoids the normalized eleven seed throughout the checked half-index range. -/
theorem far_prefix_not_dvd_eleven_of_half_cases {p e : ℕ} (hCat : p ∈ farNinePrimeList)
    (hpPrime : p.Prime) (he4 : e % 4 = 2) (htLo : 191 ≤ e / 2) (htHi : e / 2 ≤ 62317)
    (ht : (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2) :
    ¬ p ∣ (1 + 11 ^ e) / 122 := by
  have hpFloor := ((CoreTree.valid_spec far_nine_prime_tree_valid).2.2 p hCat).1
  have hpLo : 122 < p := (by decide : 122 < 58922351164924629223).trans_le hpFloor
  exact not_dvd_of_checked_prime hpPrime hpLo he4 htLo htHi ht
    (List.all_eq_true.mp far_prefix_checked p hCat)

private def prefixTreeCheck : CoreTree → Bool
  | .leaf values => values.all prefixPrimeCheck
  | .branch _ _ left right => prefixTreeCheck left && prefixTreeCheck right

private theorem checked_prime_of_tree {tree : CoreTree} (hCheck : prefixTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : prefixPrimeCheck p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem checked_prefix_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeCheck left = true) (hRight : prefixTreeCheck right = true) :
    prefixTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem near_part_1_checked : prefixTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem near_part_2_checked : prefixTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem near_part_3_checked : prefixTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem near_part_4_checked : prefixTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem near_part_5_checked : prefixTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem near_part_6_checked : prefixTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem near_part_7_checked : prefixTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem near_part_8_checked : prefixTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem near_tree_checked : prefixTreeCheck nearNinePrimeTree = true := by
  unfold nearNinePrimeTree
  exact checked_prefix_branch
    (checked_prefix_branch
      (checked_prefix_branch near_part_1_checked near_part_2_checked)
      (checked_prefix_branch near_part_3_checked near_part_4_checked))
    (checked_prefix_branch
      (checked_prefix_branch near_part_5_checked near_part_6_checked)
      (checked_prefix_branch near_part_7_checked near_part_8_checked))

private theorem close_primes_checked : ∀ p ∈ closePrimes, prefixPrimeCheck p = true := by
  decide +kernel

/-- The close primes and near catalog avoid the normalized eleven seed in the same range. -/
theorem near_prefix_not_dvd_eleven_of_half_cases {p e : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hpPrime : p.Prime) (he4 : e % 4 = 2) (htLo : 191 ≤ e / 2) (htHi : e / 2 ≤ 62317)
    (ht : (e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2) :
    ¬ p ∣ (1 + 11 ^ e) / 122 := by
  have hpLo : 122 < p := by
    rcases hCat with hClose | hNear
    · exact (by decide +kernel : ∀ q ∈ closePrimes, 122 < q) p hClose
    · exact (by decide : 122 < 58922351164924629223).trans_le
        ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 p hNear).1
  exact not_dvd_of_checked_prime hpPrime hpLo he4 htLo htHi ht
    (hCat.elim (close_primes_checked p) (checked_prime_of_tree near_tree_checked))

#print axioms far_prefix_not_dvd_eleven_of_half_cases
#print axioms near_prefix_not_dvd_eleven_of_half_cases

end OMA.Erdos1052Z11UniformElevenSeedPrefixChecks
