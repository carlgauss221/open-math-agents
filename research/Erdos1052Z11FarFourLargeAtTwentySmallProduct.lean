import Erdos1052Z11FarSmallExteriorProduct

namespace OMA.Erdos1052Z11FarFourLargeAtTwentySmallProduct

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_nine_small_prefix)

set_option exponentiation.threshold 600

/-- With four large far exteriors, the nine-prime prefix leaves at most
seven small exteriors to bound by the uniform cutoff. -/
theorem core45_far_four_large_at_twenty_small_product {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 20 → G.card = 4 → S.card ≤ 16 ∧ (∏ p ∈ S, p) ≤ 10 ^ 535 := by
  intro P T S G hCount hG
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSCard : S.card ≤ 16 := by omega
  obtain ⟨U, hUS, hUCard, hUProd⟩ :=
    core45_far_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  change U ⊆ S at hUS
  have hRestCard : (S \ U).card ≤ 7 := by
    rw [Finset.card_sdiff_of_subset hUS, hUCard]
    omega
  have hRestProd : (∏ p ∈ S \ U, p) ≤ 10 ^ 315 := calc
    _ ≤ ∏ _p ∈ S \ U, (10 : ℕ) ^ 45 :=
      Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
    _ = ((10 : ℕ) ^ 45) ^ (S \ U).card := Finset.prod_const _
    _ ≤ ((10 : ℕ) ^ 45) ^ 7 := Nat.pow_le_pow_right (by decide) hRestCard
    _ = 10 ^ 315 := by rw [← pow_mul]
  refine ⟨hSCard, ?_⟩
  rw [← Finset.prod_sdiff hUS]
  calc
    _ ≤ (10 : ℕ) ^ 315 * 10 ^ 220 := Nat.mul_le_mul hRestProd hUProd
    _ = 10 ^ 535 := (pow_add (10 : ℕ) 315 220).symm

#print axioms core45_far_four_large_at_twenty_small_product

end OMA.Erdos1052Z11FarFourLargeAtTwentySmallProduct
