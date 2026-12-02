import Erdos1052Z11SevenLargeBinaryBoundAtTwenty
import Erdos1052Z11SevenLargeElevenPowerBound
import Erdos1052Z11SevenLargeElevenExponentConstants
import Erdos1052Z11NearSmallProductOfSevenLarge
import Erdos1052Z11SixLargeAtTwentyExponents
import Erdos1052Z11ShortDivisorOfCompositeEleven
import Erdos1052Z11HigherBinaryHalfIndices

namespace OMA.Erdos1052Z11SevenLargeExponentBoundsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty
  (core45_seven_large_at_twenty_seed_counts core45_seven_large_at_twenty_binary_lt_of_product)
open OMA.Erdos1052Z11SevenLargeElevenPowerBound (core45_seven_large_eleven_power_bound)
open OMA.Erdos1052Z11SevenLargeElevenExponentConstants
  (eleven_exponent_le_137970_of_seven_large eleven_exponent_le_139358_of_seven_large)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_eleven_half_prime_or_short_product)
open OMA.Erdos1052Z11HigherBinaryHalfIndices (core45_binary_5006_and_half_prime_or_ge_12530018)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 145000

/-- Seven large exteriors at twenty bound both exponents and give a prime
binary half-index. In the absence of a close prime both bounds improve. -/
theorem core45_seven_large_at_twenty_exponent_bounds {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 7 → m ≤ 130534 ∧ e ≤ 139358 ∧
      (m / 2).Prime ∧ ((e / 2).Prime ∨ e / 2 = 191 ^ 2 ∨ e / 2 = 191 * 193 ∨ e / 2 = 193 ^ 2) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ 129230 ∧ e ≤ 137970) := by
  intro P T G m e hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  obtain ⟨_, hS13, _, _, _, hEHi, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hS13
  change m % 4 = 2 at hm4
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : m ≤ 129230 ∧ e ≤ 137970 := by
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 400 :=
      core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hS13.le
    have hmLt : m < 129233 := core45_seven_large_at_twenty_binary_lt_of_product
      (scale := 1023 * 10 ^ 594) (smallWeight := 1341) (largeWeight := 31731)
      h hS hm4 he4 hb hCore hCount hG hProd (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel)
    have hePow := core45_seven_large_eleven_power_bound (L := 1023 * 10 ^ 594)
      h hS hm4 he4 hb hCore hG hEHi hProd (by decide +kernel)
    exact ⟨by omega, eleven_exponent_le_137970_of_seven_large he4 hePow⟩
  have hBounds : m ≤ 130534 ∧ e ≤ 139358 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      have hProd : (∏ p ∈ S, p) ≤ 10 ^ 406 :=
        core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
      have hmLt : m < 130535 := core45_seven_large_at_twenty_binary_lt_of_product
        (scale := 1023 * 10 ^ 600) (smallWeight := 1361) (largeWeight := 32050)
        h hS hm4 he4 hb hCore hCount hG hProd (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel)
      have hePow := core45_seven_large_eleven_power_bound (L := 1023 * 10 ^ 600)
        h hS hm4 he4 hb hCore hG hEHi hProd (by decide +kernel)
      exact ⟨by omega, eleven_exponent_le_139358_of_seven_large he4 hePow⟩
    · obtain ⟨hmFar, heFar⟩ := hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩)
      exact ⟨hmFar.trans (by decide), heFar.trans (by decide)⟩
  have hmPrimeCases : (m / 2).Prime ∨ 12530018 ≤ m :=
    (core45_binary_5006_and_half_prime_or_ge_12530018 h hS hm4 he4 hb hCore).2
  have hmPrime := hmPrimeCases.resolve_right (by omega)
  have heCut : e / 2 < 419 * 191 := by omega
  exact ⟨hBounds.1, hBounds.2, hmPrime,
    core45_eleven_half_prime_or_short_product h hS hm4 he4 hb hCore heCut, hFar⟩

#print axioms core45_seven_large_at_twenty_exponent_bounds

end OMA.Erdos1052Z11SevenLargeExponentBoundsAtTwenty
