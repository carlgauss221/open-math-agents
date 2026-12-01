import Erdos1052Z11SixLargeSupportThrough1294
import Erdos1052Z11SeedIndexDataThrough1294
import Erdos1052Z11BinaryCatalogThrough1294
import Erdos1052Z11BinaryHalf3041Obstruction
import Erdos1052Z11CompositeSeedBlocksThrough1294
import Erdos1052Z11NearPrefixSeedsThrough1294
import Erdos1052Z11FarPrefixSeedsThrough1294

namespace OMA.Erdos1052Z11CountsThrough1294

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeSupportThrough1294 (core45_six_large_support_through_1294)
open OMA.Erdos1052Z11SixLargeElevenCasesBelow1294 (core45_eleven_cases_below_1294_at_six_large)
open OMA.Erdos1052Z11SixLargeRelativeElevenBound (core45_m_lt_relative_eleven_bound_at_six_large)
open OMA.Erdos1052Z11SixLargeBinaryHalfIndexSieve (core45_binary_half_index_mem_at_six_large)
open OMA.Erdos1052Z11SeedIndexDataThrough1294 (binaryHalvesThrough1294)
open OMA.Erdos1052Z11BinaryCatalogThrough1294 (binary_half_mem_through_1294_of_catalog)
open OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591 (core45_binary_half_ne_2591)
open OMA.Erdos1052Z11BinaryHalf3041Obstruction (core45_binary_half_ne_3041)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1294
  (binary_sophie_composite_blocks_through_1294 eleven_seed_composite_through_1294)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1294
  (near_prefix_prime_not_dvd_eleven_through_1294 near_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1294
  (far_prefix_prime_not_dvd_eleven_through_1294 far_prefix_prime_not_dvd_binary_through_1294)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11SixLargeSmallSupport (core45_small_support_product_at_eighteen)
open OMA.Erdos1052Z11SmallPrimesOfCompositeSeedBlocks (three_distinct_small_primes_of_composite_seed_blocks)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 1400

/-- At eleven exponents through 1294 the small seed factors exclude the
close profiles. In the far profiles, the three small exteriors beyond
the catalog prefix divide the normalized seeds. -/
theorem core45_far_eighteen_prefix_through_1294 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1294) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      (∀ c ∈ closePrimes, ¬ c ∣ n) ∧ T.card = 18 ∧
        (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 570 ∧
        ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
          ∀ p ∈ S \ U, p ∣ (2 ^ padicValNat 2 n + 1) / 5 ∨ p ∣ (1 + 11 ^ n.factorization 11) / 122 := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let W := fun p : ℕ => padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 →
    (∀ c ∈ closePrimes, ¬ c ∣ n) ∧ T.card = 18 ∧ (∑ p ∈ S, W p) ≤ 570 ∧
      ∃ U : Finset ℕ, U ⊆ S ∧ U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
        ∀ p ∈ S \ U, p ∣ X ∨ p ∣ Y
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e ≤ 1294 at heHi
  intro hCount hG
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have heCases : e = 1138 ∨ e = 1214 ∨ e = 1294 := by
    by_cases he : e = 1294
    · exact Or.inr (Or.inr he)
    · have hCases := core45_eleven_cases_below_1294_at_six_large h hS hm4 he4 hb hCore hCount hG
        (by change e < 1294; omega)
      exact hCases.imp_right Or.inl
  have hmRel : m < 3 * (455 + 7 * e / 4) :=
    core45_m_lt_relative_eleven_bound_at_six_large h hS hm4 he4 hb hCore hCount hG
  have hsHi : s < 4079 := by omega
  have hsCases : s ∈ binaryHalvesThrough1294 :=
    binary_half_mem_through_1294_of_catalog
      (core45_binary_half_index_mem_at_six_large h hS hm4 he4 hb hCore hCount hG)
      hsHi (core45_binary_half_ne_2591 h hS hm4 he4 hb hCore)
      (core45_binary_half_ne_3041 h hS hm4 he4 hb hCore)
  obtain ⟨hLargeCard, hBCard, hECard, _⟩ :=
    core45_six_large_support_through_1294 h hS hm4 he4 hb hCore heHi hCount hG
  change G.card = 6 at hLargeCard
  change (G.filter fun p => p ∣ X).card = 2 at hBCard
  change (G.filter fun p => p ∣ Y).card = 1 at hECard
  obtain ⟨hSCard, hSProd⟩ := core45_small_support_product_at_eighteen h hS hm4 he4 hb hCore hCount
  change S.card ≤ 12 at hSCard
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  obtain ⟨hXY, _⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  obtain ⟨A, B, hAB, hALo, hBLo, hAComp, hBComp⟩ :=
    binary_sophie_composite_blocks_through_1294 hsCases
  have hX : A * B = X := by dsimp only [X]; rwa [← hmEq]
  obtain ⟨hYLo, hYComp⟩ := eleven_seed_composite_through_1294 heCases
  have hBlocksDvd : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
  have hBB : (G.filter fun p => p ∣ A * B).card = 2 := by simpa only [hX] using hBCard
  obtain ⟨pA, hpAS, pB, hpBS, pY, hpYS, hpADvd, hpBDvd, hpYDvd, hpAB, hpAY, hpBY⟩ :=
    three_distinct_small_primes_of_composite_seed_blocks hPrime hBlocksDvd hSProd
      hALo hBLo hAComp hBComp hYComp hYLo hBB hECard
  let K : Finset ℕ := {pA,pB,pY}
  have hK : K ⊆ S := Finset.insert_subset hpAS
    (Finset.insert_subset hpBS (Finset.singleton_subset_iff.mpr hpYS))
  have hKCard : K.card = 3 := by
    change ({pA,pB,pY} : Finset ℕ).card = 3
    rw [Finset.card_insert_of_notMem (by simp [hpAB, hpAY]), Finset.card_pair hpBY]
  have hKSeed (p : ℕ) (hp : p ∈ K) : p ∣ X ∨ p ∣ Y := by
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (hX ▸ hpADvd.trans (dvd_mul_right A B))
    · exact Or.inl (hX ▸ hpBDvd.trans (dvd_mul_left B A))
    · exact Or.inr hpYDvd
  have hOutside {U : Finset ℕ} (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) : K ⊆ S \ U := by
    intro p hp
    refine Finset.mem_sdiff.mpr ⟨hK hp, fun hpU => ?_⟩
    exact (hKSeed p hp).elim (hNo p hpU).1 (hNo p hpU).2
  have hNotClose : ∀ c ∈ closePrimes, ¬ c ∣ n := by
    intro c hc hcD
    obtain ⟨U, hU, hUCard, _, hUCatalog⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcD hCount
    change U ⊆ S at hU
    have hNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, near_prefix_prime_not_dvd_eleven_through_1294 (hUCatalog p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact near_prefix_prime_not_dvd_binary_through_1294 (hUCatalog p hp)
        hsCases (hPrime p (Finset.mem_filter.mp (hU hp)).1)
    have hOut : K ⊆ S \ U := hOutside hNo
    have hCard := Finset.card_le_card hOut
    rw [hKCard, Finset.card_sdiff_of_subset hU, hUCard] at hCard
    omega
  obtain ⟨U, hU, hUCard, hUWeight, hUCatalog⟩ :=
    core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore hNotClose
  change U ⊆ S at hU
  have hNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
    refine ⟨?_, far_prefix_prime_not_dvd_eleven_through_1294 (hUCatalog p hp) heCases⟩
    dsimp only [X]
    rw [← hmEq]
    exact far_prefix_prime_not_dvd_binary_through_1294 (hUCatalog p hp)
      hsCases (hPrime p (Finset.mem_filter.mp (hU hp)).1)
  have hOut : K ⊆ S \ U := hOutside hNo
  have hOutCard := Finset.card_le_card hOut
  rw [hKCard, Finset.card_sdiff_of_subset hU, hUCard] at hOutCard
  have hExactS : S.card = 12 := by omega
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hEq : K = S \ U := Finset.eq_of_subset_of_card_le hOut (by
    rw [Finset.card_sdiff_of_subset hU, hExactS, hUCard, hKCard])
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rcases heCases with he | he | he <;> rw [he] <;> decide +kernel
  have hWeight (p : ℕ) (hp : p ∈ K) : W p = 1 := by
    have hpT := (Finset.mem_filter.mp (hK hp)).1
    have hpTwo : p ≠ 2 :=
      (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)).1
    rcases hKSeed p hp with hpX | hpY
    · exact binary_weight_of_even_seed (hPrime p hpT) hpTwo (by omega : m % 2 = 0)
        (hpX.trans (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
    · exact binary_weight_of_even_seed (hPrime p hpT) hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpY.trans (Nat.div_dvd_of_dvd h122))
  have hKWeight : (∑ p ∈ K, W p) = 3 := by
    rw [Finset.sum_congr rfl hWeight]
    simp [hKCard]
  change (∑ p ∈ U, W p) ≤ 567 at hUWeight
  have hSum := Finset.sum_sdiff (f := W) hU
  rw [← hEq, hKWeight] at hSum
  refine ⟨hNotClose, by omega, by omega, U, hU, hUCard, hUCatalog, ?_⟩
  simpa only [← hEq] using hKSeed

/-- At eleven exponents through 1294 the small seed factors exclude the
close profiles. The far profiles require all eighteen exterior primes. -/
theorem core45_far_exactly_eighteen_through_1294 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1294) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card ≤ 6 →
      (∀ c ∈ closePrimes, ¬ c ∣ n) ∧ T.card = 18 ∧
        (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 570 := by
  dsimp only
  intro hCount hG
  obtain ⟨hAbsent, hTCard, hWeight, _⟩ :=
    core45_far_eighteen_prefix_through_1294 h hS hm4 he4 hb hCore heHi hCount hG
  exact ⟨hAbsent, hTCard, hWeight⟩

#print axioms core45_far_eighteen_prefix_through_1294
#print axioms core45_far_exactly_eighteen_through_1294

end OMA.Erdos1052Z11CountsThrough1294
