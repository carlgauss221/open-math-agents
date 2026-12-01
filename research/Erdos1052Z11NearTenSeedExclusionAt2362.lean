import Erdos1052Z11SingleNonseedSeedCountsAt2362
import Erdos1052Z11NearSixLargeEighthSeedSupport
import Erdos1052Z11NearLastSmallSeedRowCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearTenSeedExclusionAt2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11SingleNonseedSeedCountsAt2362 (core45_single_large_nonseed_binary_halves_at_2362)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294 (near_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11ElevenPrefixAt2362 (near_prefix_prime_not_dvd_eleven_at_2362)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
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

/-- A catalogued close prefix and its next small minimum avoid both normalized seeds at exponent 2362. -/
theorem core45_near_prefix_insert_seed_free_at_2362 {n b c z : ℕ} {A : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → N.card = 1 → A ⊆ S → c ∈ A →
      (∀ p ∈ A, p ∈ closePrimes ∨ p ∈ nearNinePrimeList) → z ∈ S \ A →
      (∀ p ∈ T \ A, z ≤ p) → Disjoint (insert z A) K := by
  intro P T S G m e N K hCount hG hOne hAS hcA hCatalog hz hMin
  let s := m / 2
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hAT := hAS.trans hST
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hsCases : s = 2657 ∨ s = 2659 :=
    core45_single_large_nonseed_binary_halves_at_2362 h hS hm4 he4 hb hCore he hCount hG hOne
  have hsTable : s ∈ binaryHalvesThrough1294 := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  have hsAll : s ∈ nearEighteenBinaryHalfIndices := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide +kernel
  have hsOdd : Odd s := by
    rcases hsCases with hs | hs <;> rw [hs] <;> decide
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 2362 at he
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
    obtain ⟨hNoX, hNoY⟩ := not_dvd_either_seed_of_last_small_check (t := 1181)
      hpPrime hzFloor hsOdd hsAll (by decide) (by decide) (Or.inl (by norm_num)) hCheck
    rw [hmEq] at hNoX
    rw [show 2 * 1181 = e by omega] at hNoY
    exact hRaw.elim hNoX hNoY
  · rcases hSeed with hX | hY
    · have hNo := near_prefix_prime_not_dvd_binary_through_1294 (hCatalog p hpA) hsTable hpPrime
      rw [hmEq] at hNo
      exact hNo hX
    · rw [he] at hY
      exact near_prefix_prime_not_dvd_eleven_at_2362 (hCatalog p hpA) hY

#print axioms core45_near_prefix_insert_seed_free_at_2362

end OMA.Erdos1052Z11NearTenSeedExclusionAt2362
