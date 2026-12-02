import Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty
import Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty
import Erdos1052Z11SevenLargeElevenPowerBound
import Erdos1052Z11SevenLargeElevenExponentConstants

namespace OMA.Erdos1052Z11SevenLargeElevenCapsByFactorCountAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)
open OMA.Erdos1052Z11SevenLargeElevenPowerBound
  (core45_seven_large_eleven_power_bound_of_small_support)
open OMA.Erdos1052Z11SevenLargeElevenExponentConstants
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty (core45_near_seven_large_small_seed_support_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 1500

private theorem small_eleven_product_le_of_combined {n b seedBound : ℕ}
    (he4 : n.factorization 11 % 4 = 2) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let e := n.factorization 11
    let Y := (1 + 11 ^ e) / 122
    let J := S.filter (fun p => p ∣ Y)
    let K := S.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1 ∨ p ∣ 1 + 11 ^ e)
    (∏ p ∈ K, p) ≤ seedBound → (∏ p ∈ J, p) ≤ seedBound := by
  intro P T S e Y J K hKProd
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hYRaw : Y ∣ 1 + 11 ^ e := Nat.div_dvd_of_dvd h122
  have hJK : J ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, Or.inr (hpY.trans hYRaw)⟩
  have hKPos (p : ℕ) (hp : p ∈ K) : 1 ≤ p := by
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpT : p ∈ T := (Finset.mem_filter.mp hpS).1
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hpT).1
    exact (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ hpP))).pos
  exact (Finset.prod_le_prod_of_subset_of_one_le' hJK (fun p hp _ => hKPos p hp)).trans hKProd

/-- In the far profile the small eleven factors have product at most
10^180. Keeping the exact number of large factors gives four bounds. -/
theorem core45_far_seven_large_eleven_caps_by_factor_count_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 7 →
      (E.card = 1 → e ≤ 73554) ∧ (E.card = 2 → e ≤ 110242) ∧
        (E.card = 3 → e ≤ 128586) ∧ (E.card = 4 → e ≤ 137762) := by
  intro P T G e E hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨_, hSize, _, _, _, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 400 :=
    core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hSize.le
  obtain ⟨_, hKProd, _, _⟩ :=
    core45_far_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
  have hJProd : (∏ p ∈ S.filter (fun p => p ∣ (1 + 11 ^ e) / 122), p) ≤ 10 ^ 180 :=
    small_eleven_product_le_of_combined he4 hKProd
  have hPower : (11 : ℕ) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 594) ^
      (2 ^ 8 - 2 ^ (8 - E.card)) :=
    core45_seven_large_eleven_power_bound_of_small_support h hS hm4 he4 hb hCore
      hG hProd hJProd (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_73554_of_seven_large he4 hPower
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_110242_of_seven_large he4 hPower
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_128586_of_seven_large he4 hPower
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_137762_of_seven_large he4 hPower

/-- In the close profile, the thirteen small exteriors and the exact number
of large eleven seed factors give four bounds for the eleven exponent. -/
theorem core45_near_seven_large_eleven_caps_by_factor_count_at_twenty {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 7 →
      (E.card = 1 → e ≤ 74290) ∧ (E.card = 2 → e ≤ 111350) ∧
        (E.card = 3 → e ≤ 129878) ∧ (E.card = 4 → e ≤ 139142) := by
  intro P T G e E hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 406 :=
    core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
  obtain ⟨_, hKProd, _⟩ := core45_near_seven_large_small_seed_support_at_twenty
    h hS hm4 he4 hb hCore hc hcD hCount hG
  have hJProd : (∏ p ∈ S.filter (fun p => p ∣ (1 + 11 ^ e) / 122), p) ≤ 10 ^ 180 :=
    small_eleven_product_le_of_combined he4 hKProd
  have hPower : (11 : ℕ) ^ e ≤ 122 * 10 ^ 180 * (1023 * 10 ^ 600) ^
      (2 ^ 8 - 2 ^ (8 - E.card)) :=
    core45_seven_large_eleven_power_bound_of_small_support h hS hm4 he4 hb hCore
      hG hProd hJProd (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_74290_of_seven_large he4 hPower
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_111350_of_seven_large he4 hPower
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_129878_of_seven_large he4 hPower
  · intro hE
    rw [hE] at hPower
    exact eleven_exponent_le_139142_of_seven_large he4 hPower

#print axioms core45_far_seven_large_eleven_caps_by_factor_count_at_twenty
#print axioms core45_near_seven_large_eleven_caps_by_factor_count_at_twenty

end OMA.Erdos1052Z11SevenLargeElevenCapsByFactorCountAtTwenty
