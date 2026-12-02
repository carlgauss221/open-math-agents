import Erdos1052Z11SeedFreePrefixAtTwenty
import Erdos1052Z11PrefixBinaryChecksThrough11850
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SeedFreePrefixThrough11850

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11Core45SixLargeIndexCases
  (sixLargeAtTwentyBinaryHalfIndices core45_six_large_at_twenty_index_cases)
open OMA.Erdos1052Z11NearEighteenBinaryHalfCatalog (nearEighteenBinaryHalfIndices)
open OMA.Erdos1052Z11NearTenPrefixWeight457 (core45_near_ten_small_prefix_weight_le_457)
open OMA.Erdos1052Z11FarNineWeight327AtTwenty (core45_far_nine_small_prefix_weight_le_327_at_twenty)
open OMA.Erdos1052Z11PrefixBinaryChecksThrough11850
  (far_prefix_prime_not_dvd_binary_through_11850 near_prefix_prime_not_dvd_binary_through_11850)
open OMA.Erdos1052Z11NearLastSmallParentProducts (exteriorFloor)
open OMA.Erdos1052Z11NearLastSmallSeedSuccessor (core45_near_last_small_seed_successor)
open OMA.Erdos1052Z11NearSixLargeEighthSeedSupport (near_last_small_check_of_supported_shape)
open OMA.Erdos1052Z11NearLastSmallSeedRowCheck (not_dvd_either_seed_of_last_small_check)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11UniformElevenSeedPrefixChecks
  (far_prefix_not_dvd_eleven_of_half_cases near_prefix_not_dvd_eleven_of_half_cases)
open OMA.Erdos1052Z11FarEighteenElevenHalfCases (core45_eleven_half_cases_of_lt_122779)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

/-- At binary exponent at most 11850, the same small prefix avoids both
normalized seeds throughout the six-large eleven-exponent range. -/
theorem core45_seed_free_prefix_through_11850_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → m ≤ 11850 →
      ∃ U : Finset ℕ, U ⊆ S ∧ Disjoint U K ∧
        ((∃ c ∈ closePrimes, c ∣ n) → U.card = 10 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 457) ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → U.card = 9 ∧ (∑ p ∈ U, padicValNat 2 (p + 1)) ≤ 327) := by
  intro P T S G m e K hCount hG hmHi
  let s := m / 2
  have hs : s ∈ sixLargeAtTwentyBinaryHalfIndices :=
    (core45_six_large_at_twenty_index_cases h hS hm4 he4 hb hCore hCount hG).1
  have hsHi : s ≤ 5925 := by dsimp only [s]; omega
  have hsAll : s ∈ nearEighteenBinaryHalfIndices := by
    have hs' := hs
    unfold sixLargeAtTwentyBinaryHalfIndices at hs'
    exact (List.mem_filter.mp hs').1
  have heHi : e ≤ 86038 := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).2.2
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hsOdd : Odd s := Nat.odd_iff.mpr (by dsimp only [s]; omega)
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have heEven : 2 * (e / 2) = e := by omega
  obtain ⟨htLo, htCases⟩ := core45_eleven_half_cases_of_lt_122779 h hS hm4 he4 hb hCore
    (heHi.trans_lt (by decide))
  have htHi : e / 2 ≤ 62317 := by omega
  obtain ⟨hP, hBalance, hCP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hTP : T ⊆ P := Finset.sdiff_subset
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := (hP p (hTP hp)).1
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨A, hAS, hACard, hcA, hCatalog, z, hz, hMin, hUW⟩ :=
      core45_near_ten_small_prefix_weight_le_457 h hS hm4 he4 hb hCore hc hcD hCount hG
    have hDisjoint : Disjoint (insert z A) K := by
      refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
      obtain ⟨hpS, hSeed⟩ := Finset.mem_filter.mp hpK
      have hpT := hST hpS
      have hpPrime := hPrime p hpT
      rcases Finset.mem_insert.mp hpU with hpEq | hpA
      · subst p
        have h122 : 122 ∣ 1 + 11 ^ e := by
          rw [Nat.add_comm 1]
          exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
            (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
        have hzT : z ∈ T \ A := Finset.mem_sdiff.mpr ⟨hpT, (Finset.mem_sdiff.mp hz).2⟩
        have hRaw : z ∣ 2 ^ m + 1 ∨ z ∣ 1 + 11 ^ e :=
          hSeed.imp (fun hp => hp.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
            (fun hp => hp.trans (Nat.div_dvd_of_dvd h122))
        obtain ⟨j, hj, F, hF, hCard, hShape⟩ := core45_near_last_small_seed_successor
          h hS hm4 he4 hb hCore hc (hAS.trans hST) hcA hzT hMin (Finset.mem_filter.mp hpS).2 hRaw
        have hCheck := near_last_small_check_of_supported_shape hb hc hpPrime
          (Finset.mem_filter.mp hpS).2 (fun a ha => hCatalog a (Finset.mem_of_mem_erase ha))
          hj hF hCard hShape
        have hzFloor : exteriorFloor ≤ z :=
          (floor_and_cases_of_balance hP hBalance hm4 he4 hb hCP z
            (Finset.mem_sdiff.mp hpT).1 (Finset.mem_sdiff.mp hpT).2).1
        obtain ⟨hNoX, hNoY⟩ := not_dvd_either_seed_of_last_small_check
          hpPrime hzFloor hsOdd hsAll htLo htHi htCases hCheck
        rw [hmEq] at hNoX
        rw [heEven] at hNoY
        exact hRaw.elim hNoX hNoY
      · rcases hSeed with hX | hY
        · have hNo := near_prefix_prime_not_dvd_binary_through_11850 (hCatalog p hpA)
            hs hsHi hpPrime
          rw [hmEq] at hNo
          exact hNo hX
        · exact near_prefix_not_dvd_eleven_of_half_cases (hCatalog p hpA) hpPrime he4 htLo htHi
            htCases hY
    obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
    have hCard : (insert z A).card = 10 := by rw [Finset.card_insert_of_notMem hzA, hACard]
    exact ⟨insert z A, Finset.insert_subset hzS hAS, hDisjoint,
      fun _ => ⟨hCard, hUW⟩, fun hFar => (hFar c hc hcD).elim⟩
  · have hAbsent (c : ℕ) (hc : c ∈ closePrimes) : ¬ c ∣ n := fun hcD => hNear ⟨c, hc, hcD⟩
    obtain ⟨U, hUS, hCard, hUW, hCatalog⟩ := core45_far_nine_small_prefix_weight_le_327_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG
    have hDisjoint : Disjoint U K := by
      refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
      have hpPrime := hPrime p (hST (hUS hpU))
      rcases (Finset.mem_filter.mp hpK).2 with hpX | hpY
      · have hNo := far_prefix_prime_not_dvd_binary_through_11850 (hCatalog p hpU)
          hs hsHi hpPrime
        rw [hmEq] at hNo
        exact hNo hpX
      · exact far_prefix_not_dvd_eleven_of_half_cases (hCatalog p hpU) hpPrime he4 htLo htHi
          htCases hpY
    exact ⟨U, hUS, hDisjoint, fun h => (hNear h).elim, fun _ => ⟨hCard, hUW⟩⟩

/-- Both seeds together use at most four remaining small places in the
close profile and five in the far profile. -/
theorem core45_small_seed_count_le_through_11850_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let L := S.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let J := S.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 20 → G.card = 6 → m ≤ 11850 →
      (((∃ c ∈ closePrimes, c ∣ n) → L.card + J.card ≤ 4) ∧
        ((∀ c ∈ closePrimes, ¬ c ∣ n) → L.card + J.card ≤ 5)) := by
  intro P T S G m e L J hCount hG hmHi
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  obtain ⟨U, hUS, hDis, hNear, hFar⟩ :=
    core45_seed_free_prefix_through_11850_at_twenty h hS hm4 he4 hb hCore hCount hG hmHi
  change U ⊆ S at hUS
  change Disjoint U K at hDis
  have hSCard : S.card ≤ 14 := by
    have hPart : S.card + G.card = T.card := by
      simpa only [S, G, not_le] using
        Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
    omega
  have hKSub : K ⊆ S := Finset.filter_subset _ _
  have hCard : U.card + K.card ≤ 14 := by
    have hU := (Finset.card_le_card (Finset.union_subset hUS hKSub)).trans hSCard
    rwa [Finset.card_union_of_disjoint hDis] at hU
  have hXY : X.Coprime Y := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).2
  have hLJ : Disjoint L J := Finset.disjoint_left.mpr fun p hpL hpJ => by
    have hpS : p ∈ S := Finset.mem_of_mem_filter _ hpL
    have hpPrime := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hpS).1).1)))
    have hpOne : p ∣ 1 := by
      have hd := Nat.dvd_gcd (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hpJ).2
      change p ∣ X.gcd Y at hd
      rwa [hXY.gcd_eq_one] at hd
    exact hpPrime.ne_one (Nat.dvd_one.mp hpOne)
  have hK : K = L ∪ J := by
    ext p
    simp only [K, L, J, X, Y, Finset.mem_filter, Finset.mem_union, and_or_left]
  rw [hK, Finset.card_union_of_disjoint hLJ] at hCard
  exact ⟨fun h => by have hU := (hNear h).1; omega, fun h => by have hU := (hFar h).1; omega⟩

#print axioms core45_seed_free_prefix_through_11850_at_twenty
#print axioms core45_small_seed_count_le_through_11850_at_twenty

end OMA.Erdos1052Z11SeedFreePrefixThrough11850
