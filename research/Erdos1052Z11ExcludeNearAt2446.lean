import Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764
import Erdos1052Z11SingleNonseedWeightCutAt2446
import Erdos1052Z11NearPrefixSeedsBelow2764
import Erdos1052Z11NearTenPrefixValuationBounds
import Erdos1052Z11ExcludeFarAt2446
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeNearAt2446

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11ExcludeTwoLargeNonseedsBelow2764 (core45_single_large_nonseed_cases_below_2764)
open OMA.Erdos1052Z11SingleNonseedWeightCutAt2446 (core45_single_nonseed_2446_weight_and_small_total)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764
  (near_prefix_prime_not_dvd_binary_below_2764 near_prefix_prime_not_dvd_eleven_below_2764)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private small_prime_lt_cut from Erdos1052Z11ExcludeSixLargeThrough1726
open private binary_weight_le_of_bound from Erdos1052Z11LargeNonseedAtFourteen
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_584)
open OMA.Erdos1052Z11ExcludeFarAt2446 (core45_far_eleven_exponent_ne_2446)

private theorem eleven_exponent_ne_2446_of_prefix_weight {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    (∃ U ⊆ S, U.card = 10 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 584 ∧
      ∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≠ 2446 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let W (p : ℕ) := padicValNat 2 (p + 1)
  change (∃ U ⊆ S, U.card = 10 ∧ (∑ p ∈ U, W p) ≤ 584 ∧
      ∀ p ∈ U, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) →
    T.card ≤ 18 → G.card ≤ 6 → e ≠ 2446
  rintro ⟨U, hUS, hUCard, hUWeight, hCatalog⟩ hCount hG he
  obtain ⟨_, _, hmCases, hKCard, _, hSCard, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore
      (by change e < 2764; omega) hCount hG
  change m = 5314 ∨ m = 5318 at hmCases
  change K.card = 1 at hKCard
  change S.card = 12 at hSCard
  obtain ⟨_, _, _, hTotal⟩ :=
    core45_single_nonseed_2446_weight_and_small_total h hS hm4 he4 hb hCore he hCount hG
  have hSmallLower : 735 ≤ ∑ p ∈ S, W p := by
    rcases hTotal with hFirst | hSecond
    · exact hFirst.2
    · exact (by decide : (735 : ℕ) ≤ 739).trans hSecond.2
  have hSupport (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors ∧ p ≠ 2 := by
    have hpP := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hpP).1).symm
  have hmEq : 2 * (m / 2) = m := by omega
  have hsCase : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
  have hsCatalog : m / 2 ∈ binaryHalvesThrough2558 := by
    rcases hsCase with hs | hs <;> rw [hs] <;> decide +kernel
  have hKUS : Disjoint U K := by
    apply Finset.disjoint_left.mpr
    intro p hpU hpK
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hpK
    rcases hpSeed with hpX | hpY
    · exact near_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hpU) hsCatalog
        (Nat.prime_of_mem_primeFactors (hSupport p hpS).1) (by
          rw [hmEq]
          exact hpX)
    · exact near_prefix_prime_not_dvd_eleven_below_2764 (hCatalog p hpU)
        (Or.inr (Or.inl he)) hpY
  have he122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm (1 : ℕ)]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hKOne (p : ℕ) (hp : p ∈ K) : W p = 1 := by
    obtain ⟨hpS, hpSeed⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, hpTwo⟩ := hSupport p hpS
    have hpPrime := Nat.prime_of_mem_primeFactors hpP
    rcases hpSeed with hpX | hpY
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · exact binary_weight_of_even_seed hpPrime hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpY.trans (Nat.div_dvd_of_dvd he122))
  have hKWeight : (∑ p ∈ K, W p) = 1 := by
    rw [Finset.sum_congr rfl hKOne, Finset.sum_const, smul_eq_mul, mul_one, hKCard]
  have hUKS : U ∪ K ⊆ S := Finset.union_subset hUS (Finset.filter_subset _ _)
  have hRCard : (S \ (U ∪ K)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUKS, Finset.card_union_of_disjoint hKUS,
      hSCard, hUCard, hKCard]
  have hRWeight : (∑ p ∈ S \ (U ∪ K), W p) ≤ 149 := calc
    _ ≤ ∑ _p ∈ S \ (U ∪ K), (149 : ℕ) := Finset.sum_le_sum fun p hp => by
      have hpS := (Finset.mem_sdiff.mp hp).1
      obtain ⟨hpP, hpTwo⟩ := hSupport p hpS
      exact binary_weight_le_of_bound
        (small_prime_lt_cut (Nat.prime_of_mem_primeFactors hpP) hpTwo (Finset.mem_filter.mp hpS).2)
        (by decide +kernel)
    _ = 149 := by rw [Finset.sum_const, hRCard, one_nsmul]
  have hSWeight := Finset.sum_sdiff hUKS (f := W)
  rw [Finset.sum_union hKUS, hKWeight] at hSWeight
  omega

/-- With a close prime and at most six large exteriors, the bound on
the first ten weights contradicts the weight forced by exponent 2446. -/
theorem core45_near_eleven_exponent_ne_2446 {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → n.factorization 11 ≠ 2446 := by
  dsimp only
  intro hCount hG
  exact eleven_exponent_ne_2446_of_prefix_weight h hS hm4 he4 hb hCore
    (core45_near_ten_small_prefix_weight_le_584 h hS hm4 he4 hb hCore hc hcD hCount)
    hCount hG

/-- Both profiles require eleven exponent at least 2458 under the exterior
count bounds. -/
theorem core45_eleven_exponent_ge_2458_at_most_six_large {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 → 2458 ≤ n.factorization 11 := by
  dsimp only
  intro hCount hG
  by_contra! heHi
  obtain ⟨heCases, _⟩ :=
    core45_single_large_nonseed_cases_below_2764 h hS hm4 he4 hb hCore (by omega) hCount hG
  have he : n.factorization 11 = 2446 := by omega
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    exact core45_near_eleven_exponent_ne_2446 h hS hm4 he4 hb hCore hc hcD hCount hG he
  · exact core45_far_eleven_exponent_ne_2446 h hS hm4 he4 hb hCore
      (fun c hc hcD => hNear ⟨c, hc, hcD⟩) hCount hG he

#print axioms core45_near_eleven_exponent_ne_2446
#print axioms core45_eleven_exponent_ge_2458_at_most_six_large

end OMA.Erdos1052Z11ExcludeNearAt2446
