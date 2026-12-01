import Erdos1052Z11NearFourLargeAtTwentySmallProduct
import Erdos1052Z11FiveLargeAtTwentyExponentBounds
import Erdos1052Z11NearSevenLargeElevenIndexCatalog

namespace OMA.Erdos1052Z11NearFiveLargeAtTwentyExponents

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourLargeAtTwentySmallProduct (core45_near_small_product_of_card)
open OMA.Erdos1052Z11FiveLargeAtTwentyExponentBounds
  (core45_five_large_at_twenty_binary_lt core45_five_large_at_twenty_mixed_denominators_lt)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog
  (nearEighteenBinaryHalfIndices core45_binary_half_mem_below_109631)
open OMA.Erdos1052Z11NearSevenLargeElevenIndexCatalog
  (nearSevenLargeElevenPrimeIndices core45_eleven_half_prime_mem_through_62317)
open OMA.Erdos1052Z11ShortDivisorOfCompositeEleven (core45_eleven_half_prime_or_short_product)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 50000

/-- With five large exteriors in a close profile, the six short primes leave
at most nine small exteriors at the uniform cutoff. -/
theorem core45_near_five_large_at_twenty_small_product {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 5 → S.card ≤ 15 ∧ (∏ p ∈ S, p) ≤ 10 ^ 548 := by
  intro P T S G hCount hG
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hCard : S.card ≤ 15 := by omega
  exact ⟨hCard, core45_near_small_product_of_card h hS hm4 he4 hb hCore hc hcD 15 hCard⟩

private def nearFiveLargeScale : ℕ := 1023 * 10 ^ 742

def nearFiveLargeAtTwentyBinaryHalfIndices : List ℕ :=
  nearEighteenBinaryHalfIndices.filter (fun s => s ≤ 21621)

def nearFiveLargeAtTwentyElevenHalfIndices : Finset ℕ :=
  nearSevenLargeElevenPrimeIndices.filter (fun t => t ≤ 22891)

/-- The exponent bounds specialize both previously verified half-index catalogs. -/
theorem core45_near_five_large_at_twenty_exponents {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 5 →
      m ≤ 43242 ∧ e ≤ 45782 ∧ m / 2 ∈ nearFiveLargeAtTwentyBinaryHalfIndices ∧
        (e / 2).Prime ∧ e / 2 ∈ nearFiveLargeAtTwentyElevenHalfIndices := by
  intro P T G m e hCount hG
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  have hProd : (∏ p ∈ S, p) ≤ 10 ^ 548 :=
    (core45_near_five_large_at_twenty_small_product h hS hm4 he4 hb hCore hc hcD hCount hG).2
  have hScale : 1022 * ((10 : ℕ) ^ 194 * 10 ^ 548) < nearFiveLargeScale := by decide +kernel
  have hmLt : m < 43245 :=
    core45_five_large_at_twenty_binary_lt (scale := nearFiveLargeScale)
      (smallWeight := 1835) (largeWeight := 9899) h hS hm4 he4 hb hCore hCount hG hProd hScale
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  have hePow : (11 : ℕ) ^ e < nearFiveLargeScale ^ 64 :=
    core45_five_large_at_twenty_mixed_denominators_lt h hS hm4 he4 hb hCore hG hProd hScale _
      (show (11 : ℕ) ^ e ∈ D from Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have heLt : e < 45786 := by
    by_contra! hBig
    exact hePow.not_ge ((by decide +kernel : nearFiveLargeScale ^ 64 ≤ (11 : ℕ) ^ 45786).trans
      (Nat.pow_le_pow_right (by decide) hBig))
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hm : m ≤ 43242 := by omega
  have he : e ≤ 45782 := by omega
  have hsMem := (core45_binary_half_mem_below_109631 h hS hm4 he4 hb hCore
    (hm.trans (by decide))).1
  have ht : (e / 2).Prime := by
    rcases core45_eleven_half_prime_or_short_product h hS hm4 he4 hb hCore
      (show e / 2 < 419 * 191 by omega) with hPrime | h191 | hBoth | h193
    · exact hPrime
    · change e / 2 = 191 ^ 2 at h191
      omega
    · change e / 2 = 191 * 193 at hBoth
      omega
    · change e / 2 = 193 ^ 2 at h193
      omega
  have htMem := core45_eleven_half_prime_mem_through_62317 h hS hm4 he4 hb hCore ht
    (show e / 2 ≤ 62317 by omega)
  exact ⟨hm, he, List.mem_filter.mpr ⟨hsMem, decide_eq_true (by omega)⟩,
    ht, Finset.mem_filter.mpr ⟨htMem, by omega⟩⟩

#print axioms core45_near_five_large_at_twenty_small_product
#print axioms core45_near_five_large_at_twenty_exponents

end OMA.Erdos1052Z11NearFiveLargeAtTwentyExponents
