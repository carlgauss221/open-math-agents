import Erdos1052Z11NearExcludeFiveLargeAtEighteen
import Erdos1052Z11FarSmallExteriorProduct
import Erdos1052Z11NearTenSmallPrefix

namespace OMA.Erdos1052Z11SixLargeSmallSupport

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen (core45_six_large_at_eighteen)
open OMA.Erdos1052Z11FarSmallExteriorProduct (core45_far_nine_small_prefix)
open OMA.Erdos1052Z11NearTenSmallPrefix (core45_near_ten_small_prefix)

set_option exponentiation.threshold 1024

private theorem small_product_from_prefix {T U : Finset ℕ} {k a : ℕ}
    (hCount : T.card ≤ 18)
    (hLarge : 6 ≤ (T.filter (fun p => 10 ^ 45 < p)).card)
    (hSub : U ⊆ T.filter (fun p => p ≤ 10 ^ 45))
    (hSize : U.card = k) (hPrefix : (∏ p ∈ U, p) ≤ 10 ^ a) :
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    6 ≤ G.card ∧ G.card ≤ 18 - k ∧ k ≤ S.card ∧ S.card ≤ 12 ∧
      (∏ p ∈ S, p) ≤ 10 ^ (a + 45 * (18 - k - G.card)) := by
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  change 6 ≤ G.card at hLarge
  change U ⊆ S at hSub
  change 6 ≤ G.card ∧ G.card ≤ 18 - k ∧ k ≤ S.card ∧ S.card ≤ 12 ∧
    (∏ p ∈ S, p) ≤ 10 ^ (a + 45 * (18 - k - G.card))
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hAtLeast : k ≤ S.card := hSize ▸ Finset.card_le_card hSub
  have hRemaining : (S \ U).card ≤ 18 - k - G.card := by
    rw [Finset.card_sdiff_of_subset hSub, hSize]
    omega
  have hRestProduct : (∏ p ∈ S \ U, p) ≤ ((10 : ℕ) ^ 45) ^ (18 - k - G.card) := by
    apply (Finset.prod_le_pow_card (S \ U) id (10 ^ 45) ?_).trans
      (Nat.pow_le_pow_right (by decide) hRemaining)
    intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  refine ⟨hLarge, by omega, hAtLeast, by omega, ?_⟩
  rw [← Finset.prod_sdiff hSub]
  calc
    _ ≤ ((10 : ℕ) ^ 45) ^ (18 - k - G.card) * 10 ^ a :=
      Nat.mul_le_mul hRestProduct hPrefix
    _ = 10 ^ (a + 45 * (18 - k - G.card)) := by
      rw [pow_add, pow_mul]
      exact Nat.mul_comm _ _

/-- In each far profile, nine small exteriors leave room for at most nine
large ones. Each additional large exterior lowers the small product cap. -/
theorem core45_far_small_support_bounds_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 →
      6 ≤ G.card ∧ G.card ≤ 9 ∧ 9 ≤ S.card ∧ S.card ≤ 12 ∧
        (∏ p ∈ S, p) ≤ 10 ^ (220 + 45 * (9 - G.card)) := by
  dsimp only
  intro hCount
  obtain ⟨U, hSub, hSize, hProduct⟩ :=
    core45_far_nine_small_prefix h hS hm4 he4 hb hCore hAbsent
  have hLarge := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  exact small_product_from_prefix hCount hLarge hSub hSize hProduct

/-- In each close profile, ten small exteriors leave room for at most eight
large ones. The bound uses the close prime and all nine grouped cutoffs. -/
theorem core45_near_small_support_bounds_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 →
      6 ≤ G.card ∧ G.card ≤ 8 ∧ 10 ≤ S.card ∧ S.card ≤ 12 ∧
        (∏ p ∈ S, p) ≤ 10 ^ (271 + 45 * (8 - G.card)) := by
  dsimp only
  intro hCount
  obtain ⟨U, hSub, hSize, hProduct⟩ :=
    core45_near_ten_small_prefix h hS hm4 he4 hb hCore hc hcD hCount
  have hLarge := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  exact small_product_from_prefix hCount hLarge hSub hSize hProduct

/-- With both seed exponents two modulo four and at most eighteen exterior
primes, the small exterior product is bounded in either profile. -/
theorem core45_small_support_product_at_eighteen {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    T.card ≤ 18 → S.card ≤ 12 ∧ (∏ p ∈ S, p) ≤ 10 ^ 361 := by
  dsimp only
  intro hCount
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    obtain ⟨hLarge, _, _, hSmall, hProduct⟩ :=
      core45_near_small_support_bounds_at_eighteen h hS hm4 he4 hb hCore hc hcD hCount
    exact ⟨hSmall, hProduct.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · obtain ⟨hLarge, _, _, hSmall, hProduct⟩ :=
      core45_far_small_support_bounds_at_eighteen h hS hm4 he4 hb hCore
        (fun c hc hcD => hClose ⟨c, hc, hcD⟩) hCount
    exact ⟨hSmall, hProduct.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

#print axioms core45_small_support_product_at_eighteen
#print axioms core45_far_small_support_bounds_at_eighteen
#print axioms core45_near_small_support_bounds_at_eighteen

end OMA.Erdos1052Z11SixLargeSmallSupport
