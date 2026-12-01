import Erdos1052Z11NearTenPrefixWeight488
import Erdos1052Z11FarNineWeight361AtTwenty
import Erdos1052Z11NearTenSeedExclusionAt2446
import Erdos1052Z11FarPrefixSeedsBelow2764

namespace OMA.Erdos1052Z11SeedFreePrefix2446AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearTenPrefixWeight488 (core45_near_ten_small_prefix_weight_le_488)
open OMA.Erdos1052Z11FarNineWeight361AtTwenty (core45_far_nine_small_prefix_weight_le_361_at_twenty)
open OMA.Erdos1052Z11NearTenSeedExclusionAt2446 (core45_near_prefix_insert_seed_free_at_2446)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764
  (far_prefix_prime_not_dvd_binary_below_2764 far_prefix_prime_not_dvd_eleven_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

/-- The small prefix at exponent 2446 avoids both normalized seeds. -/
theorem core45_seed_free_prefix_2446_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2446)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) ∧ U.card = 9 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 361 ∨
        (∃ c ∈ closePrimes, c ∣ n) ∧ U.card = 10 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 488) := by
  intro P T S G m e K hCount hG
  change m = 5314 ∨ m = 5318 at hmCases
  have hsCases : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨A, hAS, hAC, hcA, hCatalog, z, hz, hMin, hUW⟩ :=
      core45_near_ten_small_prefix_weight_le_488 h hS hm4 he4 hb hCore hc hcD hCount hG
    have hDisjoint := core45_near_prefix_insert_seed_free_at_2446 h hS hm4 he4 hb hCore hc
      he hsCases hAS hcA hCatalog hz hMin
    obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
    have hCard : (insert z A).card = 10 := by rw [Finset.card_insert_of_notMem hzA, hAC]
    exact ⟨insert z A, Finset.insert_subset hzS hAS, hDisjoint, Or.inr ⟨⟨c, hc, hcD⟩, hCard, hUW⟩⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hCard, hUW, hCatalog⟩ := core45_far_nine_small_prefix_weight_le_361_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG
    have hsTable : m / 2 ∈ binaryHalvesThrough2558 := by
      rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
    change m % 4 = 2 at hm4
    have hmEq : 2 * (m / 2) = m := by omega
    have hDisjoint : Disjoint U K := by
      refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
      rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
      · have hpS := hUS hpU
        have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).1))
        have hNo := far_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hpU) hsTable hpPrime
        rw [hmEq] at hNo
        exact hNo hpX
      · exact far_prefix_prime_not_dvd_eleven_below_2764 (hCatalog p hpU) (Or.inr (Or.inl he)) hpY
    exact ⟨U, hUS, hDisjoint, Or.inl ⟨hAbsent, hCard, hUW⟩⟩

#print axioms core45_seed_free_prefix_2446_at_twenty

end OMA.Erdos1052Z11SeedFreePrefix2446AtTwenty
