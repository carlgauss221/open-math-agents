import Erdos1052Z11Core45ExplicitNAtTwenty
import Erdos1052Z11Core45ExponentsAtTwenty
import Erdos1052Z11FarExcludeTenLargeAtTwenty
import Erdos1052Z11SixLargeAtTwentyExponents

namespace OMA.Erdos1052Z11FarExplicitBoundsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45MixedDenominatorProductBound (core45_n_le_of_large_count_and_small_product)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11FarExcludeTenLargeAtTwenty (core45_far_at_most_nine_large_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents
  (core45_far_small_product_of_card core45_far_six_large_at_twenty_exponents)
open OMA.Erdos1052Z11SevenLargeBinaryCapsAtTwenty (core45_seven_large_binary_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeBinaryCapsAllEleven (core45_eight_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven (core45_nine_ten_large_binary_le_at_twenty)
open OMA.Erdos1052Z11NineTenLargeElevenCapsAtTwenty (core45_nine_ten_large_eleven_le_at_twenty)
open private seed_powers_lt_of_denominator_count from Erdos1052Z11Core45CoarseSmallLargeCountExponents

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200000

/-- Bounds for the two seed exponents and the integer in the profile with no
close prime and at most twenty exterior primes. -/
theorem core45_far_bounds_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 20 → padicValNat 2 n ≤ 204882 ∧ n.factorization 11 ≤ 477098 ∧
      n ≤ (10 : ℕ) ^ 1010321 := by
  intro P T hCount
  let G := T.filter (fun q => 10 ^ 45 < q)
  let S := T.filter (fun q => q ≤ 10 ^ 45)
  have hGHi : G.card ≤ 9 :=
    core45_far_at_most_nine_large_at_twenty h hS hm4 he4 hb hCore hAbsent hCount
  by_cases hNine : G.card = 9
  · have hLarge : 9 ≤ G.card := hNine.ge
    have hm : padicValNat 2 n ≤ (if G.card = 9 then 204882 else 376626) :=
      (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hLarge).2 hAbsent
    have he : n.factorization 11 ≤ (if G.card = 9 then 477098 else 874222) :=
      (core45_nine_ten_large_eleven_le_at_twenty h hS hm4 he4 hb hCore hCount hLarge).2 hAbsent
    obtain ⟨_, _, _, _, hFarProduct⟩ :=
      core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hLarge
    have hProd : (∏ q ∈ S, q) ≤ 10 ^ (45 * (10 - G.card) + 250) := hFarProduct hAbsent
    rw [hNine] at hProd
    refine ⟨by simpa only [hNine, if_true] using hm, by simpa only [hNine, if_true] using he, ?_⟩
    exact core45_n_le_of_large_count_and_small_product (p := 295) (d := 11)
      h hS hm4 he4 hb hCore (show G.card + 2 ≤ 11 by omega) (by decide) hProd
  have hSLe : S.card ≤ 20 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hCount
  have hProd : (∏ q ∈ S, q) ≤ 10 ^ 715 :=
    core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 20 hSLe
  have hD : G.card + 2 ≤ 10 := by omega
  have hPower := (seed_powers_lt_of_denominator_count (d := 10) (M := 10 ^ 715) (L := 10 ^ 913)
    h hS hm4 he4 hb hCore hD hProd (by decide +kernel)).2
  have hEleven : n.factorization 11 ≤ 477098 := by
    by_contra hAbove
    have hMonotone : (11 : ℕ) ^ 477099 ≤ 11 ^ n.factorization 11 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hCut : ((10 : ℕ) ^ 913) ^ 512 < 11 ^ 477099 := by decide +kernel
    exact (hMonotone.trans_lt (hPower.trans hCut)).false
  have hInteger : n ≤ 10 ^ 935569 :=
    core45_n_le_of_large_count_and_small_product (p := 715) (d := 10)
      h hS hm4 he4 hb hCore hD (by decide) hProd
  refine ⟨?_, hEleven, hInteger.trans (Nat.pow_le_pow_right (by decide) (by decide))⟩
  by_cases hEight : G.card = 8
  · have hm := (core45_eight_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hEight).1
    exact hm.trans (by decide)
  by_cases hSeven : G.card = 7
  · have hm := (core45_seven_large_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hSeven).1
    exact hm.trans (by decide)
  by_cases hSix : G.card = 6
  · have hm := (core45_far_six_large_at_twenty_exponents h hS hm4 he4 hb hCore hAbsent hCount hSix).1
    exact hm.trans (by decide)
  have hBinaryPower := (seed_powers_lt_of_denominator_count (d := 7) (M := 10 ^ 715) (L := 10 ^ 913)
    h hS hm4 he4 hb hCore (show G.card + 2 ≤ 7 by omega) hProd (by decide +kernel)).1
  by_contra hAbove
  have hMonotone : (2 : ℕ) ^ 204883 ≤ 2 ^ padicValNat 2 n :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hCut : ((10 : ℕ) ^ 913) ^ 64 < 2 ^ 204883 := by decide +kernel
  exact (hMonotone.trans_lt (hBinaryPower.trans hCut)).false

/-- Exceeding any bound in the far profile forces at least twenty-two
exterior primes by parity. -/
theorem core45_far_at_least_twenty_two_exteriors_of_large_value {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun q => ¬ q ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    204882 < padicValNat 2 n ∨ 477098 < n.factorization 11 ∨ (10 : ℕ) ^ 1010321 < n →
      22 ≤ T.card := by
  intro P T hAbove
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  by_contra hSmall
  have hCount : T.card ≤ 20 := by omega
  obtain ⟨hm, he, hn⟩ := core45_far_bounds_at_twenty h hS hm4 he4 hb hCore hAbsent hCount
  rcases hAbove with hm' | he' | hn'
  · exact hm'.not_ge hm
  · exact he'.not_ge he
  · exact hn'.not_ge hn

#print axioms core45_far_bounds_at_twenty
#print axioms core45_far_at_least_twenty_two_exteriors_of_large_value

end OMA.Erdos1052Z11FarExplicitBoundsAtTwenty
