import Erdos1052Z11DivisorsAfter2179742219647188991
import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11PrimeElevenSeedOrder
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.NormNum.Prime

namespace OMA.Erdos1052Z11PrefixSeedExclusionAt2918

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11PrimeElevenSeedOrder (four_mul_index_dvd_prime_sub_one_of_eleven_seed)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6 nearNinePrimeTreePart7
  nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 3000

private def prefixOrderCheck (p : ℕ) : Bool :=
  decide (61 < p ∧ (p - 1) % (4 * 1459) ≠ 0)

private def prefixTreeCheck (tree : CoreTree) : Bool :=
  tree.toList.all prefixOrderCheck

private theorem branch_check_of_checks {size pivot : ℕ} {left right : CoreTree}
    (hLeft : prefixTreeCheck left = true) (hRight : prefixTreeCheck right = true) :
    prefixTreeCheck (.branch size pivot left right) = true := by
  change (left.toList ++ right.toList).all prefixOrderCheck = true
  rw [List.all_append, show left.toList.all prefixOrderCheck = true from hLeft,
    show right.toList.all prefixOrderCheck = true from hRight]
  rfl

private theorem far_checked : prefixTreeCheck farNinePrimeTree = true := by decide +kernel

private theorem close_checked : ∀ p ∈ closePrimes, prefixOrderCheck p = true := by decide +kernel

private theorem near_part_1_checked : prefixTreeCheck nearNinePrimeTreePart1 = true := by decide +kernel
private theorem near_part_2_checked : prefixTreeCheck nearNinePrimeTreePart2 = true := by decide +kernel
private theorem near_part_3_checked : prefixTreeCheck nearNinePrimeTreePart3 = true := by decide +kernel
private theorem near_part_4_checked : prefixTreeCheck nearNinePrimeTreePart4 = true := by decide +kernel
private theorem near_part_5_checked : prefixTreeCheck nearNinePrimeTreePart5 = true := by decide +kernel
private theorem near_part_6_checked : prefixTreeCheck nearNinePrimeTreePart6 = true := by decide +kernel
private theorem near_part_7_checked : prefixTreeCheck nearNinePrimeTreePart7 = true := by decide +kernel
private theorem near_part_8_checked : prefixTreeCheck nearNinePrimeTreePart8 = true := by decide +kernel

private theorem near_checked : prefixTreeCheck nearNinePrimeTree = true :=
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

private theorem eleven_not_dvd_of_order_check {p : ℕ}
    (hCheck : prefixOrderCheck p = true) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ 2918) / 122 := by
  have hOrderCheck : 61 < p ∧ (p - 1) % (4 * 1459) ≠ 0 := of_decide_eq_true hCheck
  intro hDvd
  have hRaw : p ∣ 1 + (11 : ℕ) ^ (2 * 1459) :=
    hDvd.trans (Nat.div_dvd_of_dvd (by decide +kernel))
  exact hOrderCheck.2 (Nat.dvd_iff_mod_eq_zero.mp
    (four_mul_index_dvd_prime_sub_one_of_eleven_seed hpPrime hOrderCheck.1
      (by norm_num) (by decide +kernel) hRaw))

/-- Every possible far prefix prime fails the necessary order at exponent 2918. -/
theorem far_prefix_prime_not_dvd_eleven_at_2918 {p : ℕ}
    (hCat : p ∈ farNinePrimeList) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ 2918) / 122 :=
  eleven_not_dvd_of_order_check (List.all_eq_true.mp far_checked p hCat) hpPrime

/-- The near prefix, including the close prime, avoids the seed at exponent 2918. -/
theorem near_prefix_prime_not_dvd_eleven_at_2918 {p : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList) (hpPrime : p.Prime) :
    ¬ p ∣ (1 + 11 ^ 2918) / 122 :=
  eleven_not_dvd_of_order_check
    (hCat.elim (close_checked p) (List.all_eq_true.mp near_checked p)) hpPrime

#print axioms far_prefix_prime_not_dvd_eleven_at_2918
#print axioms near_prefix_prime_not_dvd_eleven_at_2918

end OMA.Erdos1052Z11PrefixSeedExclusionAt2918
