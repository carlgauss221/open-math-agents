import Erdos1052Z11NearTenPrefixWeight457
import Erdos1052Z11NearOrderedSmallMinimaAtTwenty
import Erdos1052Z11FarNineWeight327AtTwenty
import Erdos1052Z11FarPrefixSeedsBelow2764
import Erdos1052Z11NearPrefixSeedsBelow2764
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearLastSmallSeedRowCheck
import Erdos1052Z11UniformElevenSeedPrefixChecks
import Erdos1052Z11FarEighteenElevenHalfCases
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedFreePrefixesInElevenRange

open scoped BigOperators
open OMA.Erdos1052Z11NearTenPrefixWeight457 (core45_near_ten_small_prefix_weight_le_457)
open OMA.Erdos1052Z11FarNineWeight327AtTwenty (core45_far_nine_small_prefix_weight_le_327_at_twenty)
open OMA.Erdos1052Z11FarPrefixSeedsBelow2764
  (far_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList near_nine_prime_tree_valid)
open OMA.Erdos1052Z11FarNineCatalogData (far_nine_prime_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearOrderedSmallMinimaAtTwenty (core45_near_ordered_small_minima_at_twenty)
open OMA.Erdos1052Z11NearPrefixSeedsBelow2764
  (near_prefix_prime_not_dvd_binary_below_2764)
open OMA.Erdos1052Z11SeedIndexDataThrough2558 (binaryHalvesThrough2558)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport (near_last_small_check_of_supported_shape)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (not_dvd_either_seed_of_last_small_check)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11UniformElevenSeedPrefixChecks
  (far_prefix_not_dvd_eleven_of_half_cases near_prefix_not_dvd_eleven_of_half_cases)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 6400

private theorem half_data_in_eleven_range {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 4282 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 86038) :
    let t := n.factorization 11 / 2
    191 ≤ t ∧ t ≤ 62317 ∧ (t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) := by
  intro t
  have hClass := (core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore (by omega)).2
  exact ⟨by dsimp only [t]; omega, by dsimp only [t]; omega, hClass⟩

/-- A catalogued close prefix and its next small minimum avoid both normalized seeds throughout the eleven-exponent range. -/
theorem core45_near_prefix_insert_seed_free_in_eleven_range {n b c z : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (heLo : 4282 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 86038)
    (hmCases : padicValNat 2 n / 2 = 2657 ∨ padicValNat 2 n / 2 = 2659 ∨ padicValNat 2 n / 2 = 3761) :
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
  have hsCases : s = 2657 ∨ s = 2659 ∨ s = 3761 := hmCases
  have hsTable : s ∈ binaryHalvesThrough2558 := by
    rcases hsCases with hs | hs | hs <;> rw [hs] <;> decide +kernel
  have hsAll : s ∈ nearEighteenBinaryHalfIndices := by
    rcases hsCases with hs | hs | hs <;> rw [hs] <;> decide +kernel
  have hsOdd : Odd s := by
    rcases hsCases with hs | hs | hs <;> rw [hs] <;> decide
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  obtain ⟨htLo, htHi, htCases⟩ := half_data_in_eleven_range h hS hm4 he4 hb hCore heLo heHi
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have heEven : 2 * (e / 2) = e := by omega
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
    obtain ⟨hNoX, hNoY⟩ := not_dvd_either_seed_of_last_small_check (t := e / 2)
      hpPrime hzFloor hsOdd hsAll htLo htHi htCases hCheck
    rw [hmEq] at hNoX
    rw [heEven] at hNoY
    exact hRaw.elim hNoX hNoY
  · rcases hSeed with hX | hY
    · have hNo := near_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hpA) hsTable hpPrime
      rw [hmEq] at hNo
      exact hNo hX
    · exact near_prefix_not_dvd_eleven_of_half_cases (hCatalog p hpA) hpPrime he4 htLo htHi htCases hY

#print axioms core45_near_prefix_insert_seed_free_in_eleven_range

/-- The small prefix avoids both seeds throughout the eleven-exponent range. -/
theorem core45_seed_free_prefix_in_eleven_range {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heLo : 4282 ≤ n.factorization 11) (heHi : n.factorization 11 ≤ 86038) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → (m = 5314 ∨ m = 5318 ∨ m = 7522) →
      ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧
        ((U.card = 9 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 327 ∧ ∀ p ∈ U, p ≤ 18 * 10 ^ 28) ∨
          (U.card = 10 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 457 ∧ ∀ p ∈ U, p ≤ 5000001 * 10 ^ 31)) := by
  intro P T S G m e K hCount hG hmCases
  have hsCases : m / 2 = 2657 ∨ m / 2 = 2659 ∨ m / 2 = 3761 := by omega
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨A, hAS, hACard, hcA, hCatalog, z, hz, hMin, hUW⟩ :=
      core45_near_ten_small_prefix_weight_le_457 h hS hm4 he4 hb hCore hc hcD hCount hG
    have hDisjoint := core45_near_prefix_insert_seed_free_in_eleven_range h hS hm4 he4 hb hCore hc
      heLo heHi hsCases hAS hcA hCatalog hz hMin
    obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
    have hCard : (insert z A).card = 10 := by rw [Finset.card_insert_of_notMem hzA, hACard]
    have hST : S ⊆ T := Finset.filter_subset _ _
    have hzCap : z ≤ 5000001 * 10 ^ 31 := by
      obtain ⟨p₀, q₀, r₀, s₀, t₀, u₀, v₀, w₀, z₀, hOrder, hSub, _, _, _, _, _,
        _, _, _, _, _, _, hz₀Hi, _⟩ :=
        core45_near_ordered_small_minima_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
      let xs : List ℕ := [c, p₀, q₀, r₀, s₀, t₀, u₀, v₀, w₀, z₀]
      let V := xs.toFinset
      change xs.Pairwise (· < ·) at hOrder
      change V ⊆ S at hSub
      have hVCard : V.card = 10 := (List.toFinset_card_of_nodup (hOrder.imp ne_of_lt)).trans rfl
      have hEnd : xs = xs.take 9 ++ [z₀] := rfl
      have hPair : (xs.take 9 ++ [z₀]).Pairwise (· < ·) := hEnd ▸ hOrder
      have hVCap (p : ℕ) (hp : p ∈ V) : p ≤ z₀ := by
        have hMem : p ∈ xs := List.mem_toFinset.mp hp
        rw [hEnd] at hMem
        rcases List.mem_append.mp hMem with hpHead | hpEnd
        · exact ((List.pairwise_append.mp hPair).2.2 p hpHead z₀ (by simp)).le
        · exact (List.mem_singleton.mp hpEnd).le
      have hOutside : ∃ d ∈ V, d ∉ A := by
        by_contra! hNo
        have hCards := Finset.card_le_card (show V ⊆ A from hNo)
        omega
      obtain ⟨d, hdV, hdA⟩ := hOutside
      exact (hMin d (Finset.mem_sdiff.mpr ⟨hST (hSub hdV), hdA⟩)).trans
        ((hVCap d hdV).trans hz₀Hi.le)
    have hUCap (p : ℕ) (hp : p ∈ insert z A) : p ≤ 5000001 * 10 ^ 31 := by
      rcases Finset.mem_insert.mp hp with hpz | hpA
      · exact hpz.symm ▸ hzCap
      rcases hCatalog p hpA with hpClose | hpNear
      · exact (by decide +kernel : ∀ q ∈ closePrimes, q ≤ (5000001 : ℕ) * 10 ^ 31) p hpClose
      · exact ((CoreTree.valid_spec near_nine_prime_tree_valid).2.2 p hpNear).2.le.trans
          (by decide +kernel)
    exact ⟨insert z A, Finset.insert_subset hzS hAS, hDisjoint, Or.inr ⟨hCard, hUW, hUCap⟩⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hCard, hUW, hCatalog⟩ := core45_far_nine_small_prefix_weight_le_327_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG
    have hsTable : m / 2 ∈ binaryHalvesThrough2558 := by
      rcases hsCases with hs | hs | hs <;> rw [hs] <;> decide +kernel
    change m % 4 = 2 at hm4
    change e % 4 = 2 at he4
    obtain ⟨htLo, htHi, htCases⟩ := half_data_in_eleven_range h hS hm4 he4 hb hCore heLo heHi
    have hmEq : 2 * (m / 2) = m := by omega
    have hDisjoint : Disjoint U K := by
      refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
      have hpS := hUS hpU
      have hpPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).1))
      rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
      · have hNo := far_prefix_prime_not_dvd_binary_below_2764 (hCatalog p hpU) hsTable hpPrime
        rw [hmEq] at hNo
        exact hNo hpX
      · exact far_prefix_not_dvd_eleven_of_half_cases (hCatalog p hpU) hpPrime he4 htLo htHi htCases hpY
    have hUCap (p : ℕ) (hp : p ∈ U) : p ≤ 18 * 10 ^ 28 :=
      ((CoreTree.valid_spec far_nine_prime_tree_valid).2.2 p (hCatalog p hp)).2.le
    exact ⟨U, hUS, hDisjoint, Or.inl ⟨hCard, hUW, hUCap⟩⟩

#print axioms core45_seed_free_prefix_in_eleven_range

end OMA.Erdos1052Z11SeedFreePrefixesInElevenRange
