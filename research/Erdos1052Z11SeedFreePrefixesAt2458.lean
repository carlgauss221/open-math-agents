import Erdos1052Z11NearTenPrefixWeight457
import Erdos1052Z11FarNineWeight327AtTwenty
import Erdos1052Z11FarPrefixSeedsBelow2764
import Erdos1052Z11NearPrefixSeedsBelow2764
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearLastSmallSeedRowCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedFreePrefixesAt2458

open scoped BigOperators
open OMA.Erdos1052Z11NearTenPrefixWeight457 (core45_near_ten_small_prefix_weight_le_457)
open OMA.Erdos1052Z11FarNineWeight327AtTwenty (core45_far_nine_small_prefix_weight_le_327_at_twenty)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764
  (far_prefix_prime_not_dvd_binary_below_2764 far_prefix_prime_not_dvd_eleven_below_2764)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764
  (near_prefix_prime_not_dvd_binary_below_2764 near_prefix_prime_not_dvd_eleven_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport (near_last_small_check_of_supported_shape)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (not_dvd_either_seed_of_last_small_check)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

/-- A catalogued close prefix and its next small minimum avoid both normalized seeds at exponent 2458. -/
theorem core45_near_prefix_insert_seed_free_at_2458 {n b c z : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (he : n.factorization 11 = 2458)
    (hmCases : padicValNat 2 n / 2 = 2657 ∨ padicValNat 2 n / 2 = 2659) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    A ⊆ S → c ∈ A →
      (∀ p ∈ A, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) → z ∈ S \ A →
      (∀ p ∈ T \ A, z ≤ p) → Disjoint (insert z A) K := by
  intro P T S m e K hAS hcA hCatalog hz hMin
  let s := m / 2
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hAT := hAS.trans hST
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hsCases : s = 2657 ∨ s = 2659 := hmCases
  have hsTable : s ∈ binaryHalvesThrough2558 := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  have hsAll : s ∈ nearEighteenBinaryHalfIndices := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  have hsOdd : Odd s := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 2458 at he
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
  obtain ⟨hpS, hSeed⟩ := Finset.mem_filter.mp hpK
  have hpT := hST hpS
  have hpPrime := (hP p (hTP hpT)).1
  rcases Finset.mem_insert.mp hpU with hpEq | hpA
  · subst p
    have hzT : z ∈ T \ A := Finset.mem_sdiff.mpr ⟨hpT, (Finset.mem_sdiff.mp hz).2⟩
    have hRaw : z ∣ 2 ^ m + 1 ∨ z ∣ 1 + 11 ^ e :=
      hSeed.imp (fun hp => hp.trans (Nat.div_dvd_of_dvd h5))
        (fun hp => hp.trans (Nat.div_dvd_of_dvd h122))
    obtain ⟨j, hj, F, hF, hCard, hShape⟩ := core45_near_last_small_seed_successor
      h hS hm4 he4 hb hCore hc hAT hcA hzT hMin (Finset.mem_filter.mp hpS).2 hRaw
    have hCheck := near_last_small_check_of_supported_shape hb hc hpPrime
      (Finset.mem_filter.mp hpS).2 (fun a ha => hCatalog a (Finset.mem_of_mem_erase ha))
      hj hF hCard hShape
    have hzFloor : exteriorFloor ≤ z :=
      (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP z
        (Finset.mem_sdiff.mp hpT).1 (Finset.mem_sdiff.mp hpT).2).1
    obtain ⟨hNoX, hNoY⟩ := not_dvd_either_seed_of_last_small_check (t := 1229)
      hpPrime hzFloor hsOdd hsAll (by decide) (by decide) (Or.inl (by norm_num)) hCheck
    rw [hmEq] at hNoX
    rw [show 2 * 1229 = e by omega] at hNoY
    exact hRaw.elim hNoX hNoY
  · rcases hSeed with hX | hY
    · have hNo := near_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hpA) hsTable hpPrime
      rw [hmEq] at hNo
      exact hNo hX
    · exact near_prefix_prime_not_dvd_eleven_below_2764 (hCatalog p hpA) (Or.inr (Or.inr (Or.inl he))) hY

#print axioms core45_near_prefix_insert_seed_free_at_2458

/-- At eleven exponent 2458, both normalized seeds avoid the specified small prefix. -/
theorem core45_seed_free_prefix_at_2458 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2458) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → (m = 5314 ∨ m = 5318) →
      ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧
        ((U.card = 9 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 327) ∨
          (U.card = 10 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 457)) := by
  intro P T S G m e K hCount hG hmCases
  have hsCases : m / 2 = 2657 ∨ m / 2 = 2659 := by omega
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨A, hAS, hAC, hcA, hCatalog, z, hz, hMin, hUW⟩ :=
      core45_near_ten_small_prefix_weight_le_457 h hS hm4 he4 hb hCore hc hcD hCount hG
    have hDisjoint := core45_near_prefix_insert_seed_free_at_2458 h hS hm4 he4 hb hCore hc
      he hsCases hAS hcA hCatalog hz hMin
    obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
    have hCard : (insert z A).card = 10 := by rw [Finset.card_insert_of_notMem hzA, hAC]
    exact ⟨insert z A, Finset.insert_subset hzS hAS, hDisjoint, Or.inr ⟨hCard, hUW⟩⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hCard, hUW, hCatalog⟩ := core45_far_nine_small_prefix_weight_le_327_at_twenty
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
      · exact far_prefix_prime_not_dvd_eleven_below_2764 (hCatalog p hpU)
          (Or.inr (Or.inr (Or.inl he))) hpY
    exact ⟨U, hUS, hDisjoint, Or.inl ⟨hCard, hUW⟩⟩

#print axioms core45_seed_free_prefix_at_2458

end OMA.Erdos1052Z11SeedFreePrefixesAt2458
