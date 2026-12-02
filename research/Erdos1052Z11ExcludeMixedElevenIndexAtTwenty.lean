import Erdos1052Z11ElevenPowerAfterAbsorbingFactors
import Erdos1052Z11SevenLargeMixedElevenTwoFactors
import Erdos1052Z11SevenLargeIndexCasesAtTwenty

namespace OMA.Erdos1052Z11ExcludeMixedElevenIndexAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11SevenLargeMixedElevenTwoFactors (core45_mixed_eleven_two_bounded_factors_at_twenty)
open OMA.Erdos1052Z11ElevenPowerAfterAbsorbingFactors (core45_eleven_power_le_after_absorbing_factors)
open OMA.Erdos1052Z11SevenLargeIndexCasesAtTwenty (core45_seven_large_at_twenty_index_cases)
open OMA.Erdos1052Z11SevenLargeElevenIndexCatalogAtTwenty (sevenLargeElevenPrimeIndicesAtTwenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 80000

/-- The two short eleven factors leave six ranks below the eleven power.
The two available ranks for the remaining factors cannot support the mixed index. -/
theorem core45_exclude_mixed_eleven_index_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 7 → n.factorization 11 / 2 ≠ 191 * 193 := by
  intro P T G hCount hG ht
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let e := n.factorization 11
  let Q := (11 : ℕ) ^ e
  let E := G.filter (fun p => p ∣ (1 + Q) / 122)
  let L : ℕ := 1023 * 10 ^ 1396
  change e / 2 = 191 * 193 at ht
  change e % 4 = 2 at he4
  have he : e = 73726 := by omega
  obtain ⟨_, hSize, _, _, _, hEHi, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  change E.card ≤ 4 at hEHi
  have hSProd : (∏ p ∈ S, p) ≤ 10 ^ 406 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcD⟩ := hClose
      exact core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    · have hFar := core45_far_small_product_of_card h hS hm4 he4 hb hCore
        (fun c hc hcD => hClose ⟨c, hc, hcD⟩) 13 hSize.le
      exact hFar.trans (by decide +kernel)
  obtain ⟨F, hFE, hFCard, hFProd, _⟩ :=
    core45_mixed_eleven_two_bounded_factors_at_twenty h hS hm4 he4 hb hCore hCount hG ht
  change F ⊆ E at hFE
  have hRest : (E \ F).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hFE, hFCard]
    omega
  have hFloor : L ^ (2 ^ (G.card + 1 - F.card - 1)) ≤ Q := by
    rw [hG, hFCard]
    dsimp only [L, Q]
    rw [he]
    decide +kernel
  have hBound := core45_eleven_power_le_after_absorbing_factors (L := L)
    h hS hm4 he4 hb hCore hG.le hSProd F hFE hFProd (by decide +kernel) hFloor
  change Q ≤ 122 * (10 ^ 406 * (10 ^ 796 *
    L ^ (2 ^ (G.card + 1 - F.card) - 2 ^ (G.card + 1 - F.card - (E \ F).card)))) at hBound
  rw [hG, hFCard] at hBound
  have hExp : (2 : ℕ) ^ 6 - 2 ^ (6 - (E \ F).card) ≤ 48 := by
    have hLo : (2 : ℕ) ^ 4 ≤ 2 ^ (6 - (E \ F).card) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have hHi : Q ≤ 122 * (10 ^ 406 * (10 ^ 796 * L ^ 48)) :=
    hBound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < L) hExp))))
  have hTooSmall : 122 * (10 ^ 406 * (10 ^ 796 * L ^ 48)) < Q := by
    dsimp only [L, Q]
    rw [he]
    decide +kernel
  exact hTooSmall.not_ge hHi

/-- The catalog of eleven half-indices reduces to primes and the two squares. -/
theorem core45_seven_large_at_twenty_eleven_prime_or_squares {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let t := n.factorization 11 / 2
    T.card ≤ 20 → G.card = 7 →
      (t.Prime ∧ t ∈ sevenLargeElevenPrimeIndicesAtTwenty) ∨ t = 191 ^ 2 ∨ t = 193 ^ 2 := by
  intro P T G t hCount hG
  have hMixed := core45_exclude_mixed_eleven_index_at_twenty h hS hm4 he4 hb hCore hCount hG
  rcases (core45_seven_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).2.2.1 with
    hPrime | h191 | hMiddle | h193
  · exact Or.inl hPrime
  · exact Or.inr (Or.inl h191)
  · exact (hMixed hMiddle.1).elim
  · exact Or.inr (Or.inr h193)

#print axioms core45_exclude_mixed_eleven_index_at_twenty
#print axioms core45_seven_large_at_twenty_eleven_prime_or_squares

end OMA.Erdos1052Z11ExcludeMixedElevenIndexAtTwenty
