import Erdos1052Z11SmallBinarySupportForTwoLargeElevenNearFirst
import Erdos1052Z11SmallBinarySupportForTwoLargeElevenNearSecond
import Erdos1052Z11FarNineSmallPrefixWeight
import Erdos1052Z11NearTenPrefixValuationBounds
import Erdos1052Z11SixLargeSmallSupport

namespace OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11EarlyFarSeedPrefixExclusion (early_far_prime_not_dvd_binary)
open OMA.Erdos1052Z11EarlyNearSeedPrefixExclusion (early_near_prime_not_dvd_binary)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_584)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)

set_option maxRecDepth 24000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 8000

private theorem binary_far_tree_checked : binaryPrefixTreeCheck farNinePrimeTree = true := by
  decide +kernel

private theorem binary_near_tree_checked : binaryPrefixTreeCheck nearNinePrimeTree = true :=
  binary_prefix_branch_of_checks (size := 7150) (pivot := 52976280099104918601852716301048997)
    (binary_prefix_branch_of_checks (size := 3575) (pivot := 155584290694644343131942246416383)
      (binary_prefix_branch_of_checks (size := 1787) (pivot := 555744822012244173745307767807)
        near_part_1_binary_checked near_part_2_binary_checked)
      (binary_prefix_branch_of_checks (size := 1788) (pivot := 3919552781254213051187031355534927)
        near_part_3_binary_checked near_part_4_binary_checked))
    (binary_prefix_branch_of_checks (size := 3575) (pivot := 2759365161742270170970266233944408063)
      (binary_prefix_branch_of_checks (size := 1787) (pivot := 439898402831351004766838391299663251)
        near_part_5_binary_checked near_part_6_binary_checked)
      (binary_prefix_branch_of_checks (size := 1788) (pivot := 12820296468332833691689467445196020543)
        near_part_7_binary_checked near_part_8_binary_checked))

private theorem binary_close_checked : ∀ p ∈ closePrimes, binaryPrefixCell p = true := by
  decide +kernel

/-- A prime in the far prefix avoids the binary seed at each of the twelve half-indices. -/
theorem far_prefix_not_dvd_binary_for_two_large_eleven {p s : ℕ}
    (hCat : p ∈ farNinePrimeList) (hs : s ∈ twoLargeElevenBinaryHalves) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases two_large_eleven_binary_half_cases hs with hEarly | hAdditional
  · exact early_far_prime_not_dvd_binary hCat hEarly hpPrime
  · exact additional_binary_not_dvd_of_cell
      (binary_prefix_cell_of_tree binary_far_tree_checked hCat) hAdditional hpPrime

/-- A prime in the near prefix avoids the same twelve binary seeds. -/
theorem near_prefix_not_dvd_binary_for_two_large_eleven {p s : ℕ}
    (hCat : p ∈ closePrimes ∨ p ∈ nearNinePrimeList)
    (hs : s ∈ twoLargeElevenBinaryHalves) (hpPrime : p.Prime) :
    ¬ p ∣ (2 ^ (2 * s) + 1) / 5 := by
  rcases two_large_eleven_binary_half_cases hs with hEarly | hAdditional
  · exact early_near_prime_not_dvd_binary hCat hEarly hpPrime
  · exact additional_binary_not_dvd_of_cell
      (hCat.elim (binary_close_checked p) (binary_prefix_cell_of_tree binary_near_tree_checked))
      hAdditional hpPrime

private theorem small_binary_support_bound_of_prefix {S Q U : Finset ℕ} {k : ℕ}
    (hSmall : ∀ p ∈ S, p ≤ (10 : ℕ) ^ 45) (hCount : S.card ≤ 12)
    (hSub : U ⊆ S) (hRoom : 12 ≤ U.card + k) (hNo : ∀ p ∈ U, p ∉ Q) :
    (∏ p ∈ S ∩ Q, p) ≤ (10 : ℕ) ^ (45 * k) := by
  have hSupport : S ∩ Q ⊆ S \ U := by
    intro p hp
    obtain ⟨hpS, hpQ⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpS, fun hpU => hNo p hpU hpQ⟩
  have hCard := Finset.card_le_card hSupport
  rw [Finset.card_sdiff_of_subset hSub] at hCard
  have hAtMost : (S ∩ Q).card ≤ k := by omega
  have hFactor : ∀ p ∈ S ∩ Q, p ≤ (10 : ℕ) ^ 45 :=
    fun p hp => hSmall p (Finset.mem_inter.mp hp).1
  calc
    _ ≤ ((10 : ℕ) ^ 45) ^ (S ∩ Q).card :=
      Finset.prod_le_pow_card (S ∩ Q) id (10 ^ 45) hFactor
    _ ≤ ((10 : ℕ) ^ 45) ^ k :=
      Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hAtMost
    _ = (10 : ℕ) ^ (45 * k) := (pow_mul _ _ _).symm

/-- At most three small exterior primes can contribute to the normalized binary seed. -/
theorem core45_small_binary_support_le_135_at_two_large_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hCount : let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
      (P \ coreWith2179742219647188991 b).card ≤ 18)
    (hs : padicValNat 2 n / 2 ∈ twoLargeElevenBinaryHalves) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 135 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
  let s := padicValNat 2 n / 2
  change (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 135
  have hmEq : 2 * s = padicValNat 2 n := by dsimp only [s]; omega
  have hSmall (p : ℕ) (hp : p ∈ S) : p ≤ (10 : ℕ) ^ 45 := (Finset.mem_filter.mp hp).2
  have hSmallCount : S.card ≤ 12 :=
    (core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount).1
  have hPrime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))
  have hBound {U : Finset ℕ} {k : ℕ} (hSub : U ⊆ S) (hRoom : 12 ≤ U.card + k)
      (hNo : ∀ p ∈ U, p.Prime → ¬ p ∣ (2 ^ (2 * s) + 1) / 5) :
      (∏ p ∈ S ∩ Q, p) ≤ (10 : ℕ) ^ (45 * k) := by
    apply small_binary_support_bound_of_prefix hSmall hSmallCount hSub hRoom
    intro p hpU hpQ
    have hDvd : p ∣ (2 ^ padicValNat 2 n + 1) / 5 := (Finset.mem_filter.mp hpQ).2
    rw [← hmEq] at hDvd
    exact hNo p hpU (hPrime p (hSub hpU)) hDvd
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨U, hSub, hSize, _, hCat⟩ :=
      core45_near_ten_small_prefix_weight_le_584 h hS hm4 he4 hb hCore hc hcD hCount
    have hNear : (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 90 :=
      hBound (k := 2) hSub (by omega)
        (fun p hp hpPrime => near_prefix_not_dvd_binary_for_two_large_eleven (hCat p hp) hs hpPrime)
    exact hNear.trans (Nat.pow_le_pow_right (by decide) (by decide))
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    obtain ⟨U, hSub, hSize, _, hCat⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hAbsent
    exact hBound (k := 3) hSub (by omega)
      (fun p hp hpPrime => far_prefix_not_dvd_binary_for_two_large_eleven (hCat p hp) hs hpPrime)

#print axioms far_prefix_not_dvd_binary_for_two_large_eleven
#print axioms near_prefix_not_dvd_binary_for_two_large_eleven
#print axioms core45_small_binary_support_le_135_at_two_large_eleven

end OMA.Erdos1052Z11SmallBinarySupportForTwoLargeEleven
