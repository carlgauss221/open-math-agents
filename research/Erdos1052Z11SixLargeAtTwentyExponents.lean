import Erdos1052Z11AtTwentyMixedExponentBounds
import Erdos1052Z11NearFourLargeAtTwentySmallProduct

namespace OMA.Erdos1052Z11SixLargeAtTwentyExponents

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_nine_small_prefix)
open OMA.Erdos1052Z11NearFourLargeAtTwentySmallProduct (core45_near_small_product_of_card)
open OMA.Erdos1052Z11AtTwentyMixedExponentBounds
  (core45_mixed_denominators_lt_of_small_product core45_at_twenty_binary_lt_of_small_product)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 100000

private theorem small_card_le_fourteen {T : Finset ℕ}
    (hCount : T.card ≤ 20) (hG : (T.filter (fun p => 10 ^ 45 < p)).card = 6) :
    (T.filter (fun p => p ≤ 10 ^ 45)).card ≤ 14 := by
  have hPartition : (T.filter (fun p => p ≤ (10 : ℕ) ^ 45)).card +
      (T.filter (fun p => (10 : ℕ) ^ 45 < p)).card = T.card := by
    simpa only [not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  omega

/-- The nine small far exteriors bound the product after adding the
remaining small exteriors. -/
theorem core45_far_small_product_of_card {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    ∀ k : ℕ, S.card ≤ k → (∏ p ∈ S, p) ≤ 10 ^ (45 * (k - 9) + 220) := by
  intro P T S k hSize
  obtain ⟨U, hUS, hUCard, hUProd⟩ := core45_far_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hRestCard : (S \ U).card ≤ k - 9 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    exact Nat.sub_le_sub_right hSize 9
  have hRestProd : (∏ p ∈ S \ U, p) ≤ 10 ^ (45 * (k - 9)) := calc
    _ ≤ ∏ _p ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := Finset.prod_const _
    _ ≤ ((10 : ℕ) ^ 45) ^ (k - 9) := Nat.pow_le_pow_right (by decide) hRestCard
    _ = _ := (pow_mul (10 : ℕ) 45 (k - 9)).symm
  rw [← Finset.prod_sdiff hUS]
  calc
    _ ≤ (10 : ℕ) ^ (45 * (k - 9)) * 10 ^ 220 := Nat.mul_le_mul hRestProd hUProd
    _ = _ := (pow_add (10 : ℕ) (45 * (k - 9)) 220).symm

theorem core45_far_six_large_at_twenty_small_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → S.card ≤ 14 ∧ (∏ p ∈ S, p) ≤ 10 ^ 445 := by
  intro P T S G hCount hG
  have hSize := small_card_le_fourteen hCount hG
  exact ⟨hSize, core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 14 hSize⟩

theorem core45_near_six_large_at_twenty_small_product {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → S.card ≤ 14 ∧ (∏ p ∈ S, p) ≤ 10 ^ 503 := by
  intro P T S G hCount hG
  have hSize := small_card_le_fourteen hCount hG
  exact ⟨hSize, core45_near_small_product_of_card h hS hm4 he4 hb hCore hc hcD 14 hSize⟩

/-- Instantiate the eight-denominator and binary-anchor bounds using
only a product bound for the small exteriors and closed arithmetic. -/
theorem core45_six_large_at_twenty_exponents_of_small_product
    {n b M scale smallWeight largeWeight binaryCut elevenCut : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → (∏ p ∈ S, p) ≤ M →
    1022 * (10 ^ 194 * M) < scale →
    2 ^ 14 * M < 2 ^ (smallWeight + 1) →
    scale ^ 8 + 1 < 2 ^ (largeWeight + 1) →
    385 + smallWeight + 4 * largeWeight < binaryCut →
    385 + smallWeight + 3 * largeWeight + (binaryCut / 4 + 6) ≤ binaryCut →
    5 * (M * (scale ^ 8) ^ 3) < 2 ^ (2 * (binaryCut / 4)) →
    scale ^ 128 ≤ 11 ^ elevenCut →
    padicValNat 2 n < binaryCut ∧ n.factorization 11 < elevenCut := by
  intro P T S G hCount hG hSProd hScale hSmallPow hLargePow hMass hHeavy hBlockPow hElevenPow
  have hmHi := core45_at_twenty_binary_lt_of_small_product (count := 6)
    h hS hm4 he4 hb hCore (by decide) (by decide) hCount hG hSProd hScale
    hSmallPow hLargePow (by omega) (by omega) hBlockPow
  have hePowMem : (11 : ℕ) ^ n.factorization 11 ∈
      insert (2 ^ padicValNat 2 n) (insert (11 ^ n.factorization 11) G) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMixed := core45_mixed_denominators_lt_of_small_product
    h hS hm4 he4 hb hCore (show G.card ≤ 7 by omega) hSProd hScale _ hePowMem
  have hElevenUpper : (11 : ℕ) ^ n.factorization 11 < scale ^ 128 := by
    change (11 : ℕ) ^ n.factorization 11 < scale ^ (2 ^ (G.card + 1)) at hMixed
    rw [hG] at hMixed
    exact hMixed
  refine ⟨hmHi, ?_⟩
  by_contra! heTooLarge
  exact hElevenUpper.not_ge (hElevenPow.trans (Nat.pow_le_pow_right (by decide) heTooLarge))

/-- Both exponents are bounded in either far profile with six large exteriors. -/
theorem core45_far_six_large_at_twenty_exponents {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → padicValNat 2 n ≤ 105330 ∧ n.factorization 11 ≤ 78910 := by
  intro P T G hCount hG
  have hProd := (core45_far_six_large_at_twenty_small_product
    h hS hm4 he4 hb hCore hAbsent hCount hG).2
  obtain ⟨hmHi, heHi⟩ := core45_six_large_at_twenty_exponents_of_small_product
    (M := 10 ^ 445) (scale := 1023 * 10 ^ 639)
    (smallWeight := 1492) (largeWeight := 17061) (binaryCut := 105333) (elevenCut := 78911)
    h hS hm4 he4 hb hCore hCount hG hProd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by omega, by omega⟩

/-- Both exponents are bounded in any close profile with six large exteriors. -/
theorem core45_near_six_large_at_twenty_exponents {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 6 → padicValNat 2 n ≤ 114966 ∧ n.factorization 11 ≤ 86038 := by
  intro P T G hCount hG
  have hProd := (core45_near_six_large_at_twenty_small_product
    h hS hm4 he4 hb hCore hc hcD hCount hG).2
  obtain ⟨hmHi, heHi⟩ := core45_six_large_at_twenty_exponents_of_small_product
    (M := 10 ^ 503) (scale := 1023 * 10 ^ 697)
    (smallWeight := 1684) (largeWeight := 18603) (binaryCut := 114968) (elevenCut := 86040)
    h hS hm4 he4 hb hCore hCount hG hProd (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨by omega, by omega⟩

#print axioms core45_far_small_product_of_card
#print axioms core45_far_six_large_at_twenty_small_product
#print axioms core45_near_six_large_at_twenty_small_product
#print axioms core45_six_large_at_twenty_exponents_of_small_product
#print axioms core45_far_six_large_at_twenty_exponents
#print axioms core45_near_six_large_at_twenty_exponents

end OMA.Erdos1052Z11SixLargeAtTwentyExponents
