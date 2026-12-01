import Erdos1052Z11BinaryCasesThrough1726
import Erdos1052Z11CompositeSeedBlocksThrough1726
import Erdos1052Z11NearPrefixSeedsThrough1726
import Erdos1052Z11FarPrefixSeedsThrough1726
import Erdos1052Z11TwoLargeNonseedsThrough1726
import Erdos1052Z11SmallSeedPrimePacking
import Erdos1052Z11SixLargeNormalizedElevenChain
import Erdos1052Z11SixLargeElevenCasesThrough1726
import Erdos1052Z11Core45ExteriorParity
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11CountsThrough1726

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen (core45_six_large_at_eighteen)
open OMA.Erdos1052Z11Core45ExteriorParity (core45_even_exterior_card)
open OMA.Erdos1052Z11BinaryCasesThrough1726 (core45_binary_half_mem_through_1726_at_six_large)
open OMA.Erdos1052Z11SixLargeElevenCasesThrough1726 (core45_eleven_cases_through_1726_at_six_large)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726
  (binary_sophie_composite_blocks_through_1726 eleven_seed_composite_through_1726)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1726
  (near_prefix_prime_not_dvd_eleven_through_1726 near_prefix_prime_not_dvd_binary_through_1726)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1726
  (far_prefix_prime_not_dvd_eleven_through_1726 far_prefix_prime_not_dvd_binary_through_1726)
open OMA.Erdos1052Z11TwoLargeNonseedsThrough1726 (core45_two_large_nonseeds_through_1726)
open OMA.Erdos1052Z11SmallSeedPrimePacking (small_seed_count_ge_large_nonseed_count)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11SixLargeNormalizedElevenChain (core45_six_large_nonseed_weight_budget_1408)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open private weight_bound_of_prefix from Erdos1052Z11SixLargeNormalizedElevenChain

set_option exponentiation.threshold 1800

private theorem small_weight_of_disjoint_prefix_and_seed {S U K : Finset ℕ}
    (hS : S.card ≤ 12) (hCut : ∀ p ∈ S, p ≤ 10 ^ 45)
    (hU : U ⊆ S) (hK : K ⊆ S) (hDisj : Disjoint U K)
    (hW : ∀ p ∈ K, padicValNat 2 (p + 1) = 1) :
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤
      (∑ p ∈ U, padicValNat 2 (p + 1)) + K.card + (12 - (U.card + K.card)) * 149 := by
  have hBound := weight_bound_of_prefix (Finset.union_subset hU hK) hS hCut
  rw [Finset.sum_union hDisj, Finset.card_union_of_disjoint hDisj,
    Finset.sum_congr rfl hW] at hBound
  simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_one] using hBound

/-- The three composite seed factors require at least as many small
seed primes as large primes outside both seeds. -/
theorem core45_small_seed_count_ge_large_nonseed_count_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    let K := S.filter (fun p => p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122)
    T.card ≤ 18 → G.card ≤ 6 → N.card ≤ K.card := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → N.card ≤ K.card
  intro hCount hG
  change m % 4 = 2 at hm4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have heCases : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
    core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hsCases := core45_binary_half_mem_through_1726_at_six_large
    h hS hm4 he4 hb hCore heHi hCount hG
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rcases heCases with hCase | hCase | hCase <;> rw [hCase] <;> decide +kernel
  obtain ⟨A, B, hAB, hALo, hBLo, hNA, hNB⟩ := binary_sophie_composite_blocks_through_1726 hsCases
  have hX : A * B = X := by dsimp only [X]; rwa [← hmEq]
  obtain ⟨hYLo, hNY⟩ := eleven_seed_composite_through_1726 heCases
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocks : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
  have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
  have hPack := small_seed_count_ge_large_nonseed_count hPrime hBlocks
    (hOne.trans_lt hALo) (hOne.trans_lt hBLo) hYLo hNA hNB hNY hG
  have hNSub : N ⊆ G.filter (fun p => ¬ p ∣ A * B * Y) := by
    intro p hp
    obtain ⟨hpG, hpX, hpY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpG, fun hpBlock => ?_⟩
    rw [hX] at hpBlock
    rcases (hPrime p (Finset.mem_filter.mp hpG).1).dvd_mul.mp hpBlock with hx | hy
    · exact hpX (hx.trans (Nat.div_dvd_of_dvd h5))
    · exact hpY (hy.trans (Nat.div_dvd_of_dvd h122))
  have hKSub : S.filter (fun p => p ∣ A * B * Y) ⊆ K := by
    intro p hp
    obtain ⟨hpS, hpBlock⟩ := Finset.mem_filter.mp hp
    rw [hX] at hpBlock
    exact Finset.mem_filter.mpr ⟨hpS, (hPrime p (Finset.mem_filter.mp hpS).1).dvd_mul.mp hpBlock⟩
  exact (Finset.card_le_card hNSub).trans (hPack.trans (Finset.card_le_card hKSub))

/-- In this eleven-exponent window, both profiles require eighteen exterior
primes. The two short catalogs miss the seed supports, which sharpens the
binary weight of the small primes and forces the close profile to have two
large primes outside the seeds. -/
theorem core45_exterior_counts_through_1726 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heHi : n.factorization 11 ≤ 1726) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
    T.card ≤ 18 → G.card ≤ 6 →
      T.card = 18 ∧ S.card = 12 ∧ G.card = 6 ∧ 2 ≤ N.card ∧ N.card ≤ 3 ∧
      (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 728 ∧
      ((∃ c ∈ closePrimes, c ∣ n) → N.card = 2) ∧
      (N.card = 3 → (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 570 ∧
        ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
          ∀ p ∈ S \ U, p ∣ (2 ^ m + 1) / 5 ∨ p ∣ (1 + 11 ^ e) / 122) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let m := padicValNat 2 n
  let s := m / 2
  let e := n.factorization 11
  let X := (2 ^ m + 1) / 5
  let Y := (1 + 11 ^ e) / 122
  let N := G.filter (fun p => (¬ p ∣ 2 ^ m + 1) ∧ (¬ p ∣ 1 + 11 ^ e))
  let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
  let W := fun p : ℕ => padicValNat 2 (p + 1)
  change T.card ≤ 18 → G.card ≤ 6 →
    T.card = 18 ∧ S.card = 12 ∧ G.card = 6 ∧ 2 ≤ N.card ∧ N.card ≤ 3 ∧
    (∑ p ∈ S, W p) ≤ 728 ∧ ((∃ c ∈ closePrimes, c ∣ n) → N.card = 2) ∧
    (N.card = 3 → (∑ p ∈ S, W p) ≤ 570 ∧
      ∃ U ⊆ S, U.card = 9 ∧ (∀ p ∈ U, p ∈ farNinePrimeList) ∧
        ∀ p ∈ S \ U, p ∣ X ∨ p ∣ Y)
  intro hCount hG
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have heCases : e = 1574 ∨ e = 1646 ∨ e = 1658 :=
    core45_eleven_cases_through_1726_at_six_large h hS hm4 he4 hb hCore heHi hCount hG
  have hsCases := core45_binary_half_mem_through_1726_at_six_large
    h hS hm4 he4 hb hCore heHi hCount hG
  have hGLo : 6 ≤ G.card := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hNLo : 2 ≤ N.card := core45_two_large_nonseeds_through_1726
    h hS hm4 he4 hb hCore heHi hCount hG
  obtain ⟨_, _, _, _, hNHi, _⟩ := core45_six_large_nonseed_weight_budget_1408
    h hS hm4 he4 hb hCore hCount hG
  change N.card ≤ 3 at hNHi
  have hEven : T.card % 2 = 0 := core45_even_exterior_card h hS hm4 he4 hb hCore
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSize : S.card ≤ 12 := by omega
  have hCut (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by
    rcases heCases with hCase | hCase | hCase <;> rw [hCase] <;> decide +kernel
  have hSupport : N.card ≤ K.card :=
    core45_small_seed_count_ge_large_nonseed_count_through_1726
      h hS hm4 he4 hb hCore heHi hCount hG
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hKWeight (p : ℕ) (hp : p ∈ K) : W p = 1 := by
    have hpT := (Finset.mem_filter.mp (hKS hp)).1
    have hpTwo : p ≠ 2 :=
      (Finset.mem_erase.mp (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hpT).1)).1
    rcases (Finset.mem_filter.mp hp).2 with hpX | hpY
    · exact binary_weight_of_even_seed (hPrime p hpT) hpTwo
        (by omega : m % 2 = 0) (hpX.trans (Nat.div_dvd_of_dvd h5))
    · exact binary_weight_of_even_seed (hPrime p hpT) hpTwo (by omega : e % 2 = 0)
        (by simpa only [Nat.add_comm] using hpY.trans (Nat.div_dvd_of_dvd h122))
  have hDisjoint {U : Finset ℕ} (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) :
      Disjoint U K := by
    refine Finset.disjoint_left.mpr fun p hpU hpK => ?_
    exact (Finset.mem_filter.mp hpK).2.elim (hNo p hpU).1 (hNo p hpU).2
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcDvd⟩ := hClose
    obtain ⟨U, hUS, hUCard, hWeight, hCatalog⟩ :=
      core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
    change U ⊆ S at hUS
    have hNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, near_prefix_prime_not_dvd_eleven_through_1726 (hCatalog p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact near_prefix_prime_not_dvd_binary_through_1726 (hCatalog p hp) hsCases
        (hPrime p (Finset.mem_filter.mp (hUS hp)).1)
    have hDisj := hDisjoint hNo
    have hCard := Finset.card_le_card (Finset.union_subset hUS hKS)
    rw [Finset.card_union_of_disjoint hDisj, hUCard] at hCard
    have hBound := small_weight_of_disjoint_prefix_and_seed hSize hCut hUS hKS hDisj hKWeight
    change (∑ p ∈ S, W p) ≤ (∑ p ∈ U, W p) + K.card + (12 - (U.card + K.card)) * 149 at hBound
    rw [hUCard, show K.card = 2 by omega] at hBound
    change (∑ p ∈ U, W p) ≤ 726 at hWeight
    exact ⟨by omega, by omega, by omega, hNLo, hNHi, by omega,
      fun _ => by omega, fun hEq => (show False by omega).elim⟩
  · obtain ⟨U, hUS, hUCard, hWeight, hCatalog⟩ :=
      core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore
        (fun c hc hcDvd => hClose ⟨c, hc, hcDvd⟩)
    change U ⊆ S at hUS
    have hNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
      refine ⟨?_, far_prefix_prime_not_dvd_eleven_through_1726 (hCatalog p hp) heCases⟩
      dsimp only [X]
      rw [← hmEq]
      exact far_prefix_prime_not_dvd_binary_through_1726 (hCatalog p hp) hsCases
        (hPrime p (Finset.mem_filter.mp (hUS hp)).1)
    have hDisj := hDisjoint hNo
    have hCard := Finset.card_le_card (Finset.union_subset hUS hKS)
    rw [Finset.card_union_of_disjoint hDisj, hUCard] at hCard
    have hBound := small_weight_of_disjoint_prefix_and_seed hSize hCut hUS hKS hDisj hKWeight
    change (∑ p ∈ S, W p) ≤ (∑ p ∈ U, W p) + K.card + (12 - (U.card + K.card)) * 149 at hBound
    rw [hUCard] at hBound
    change (∑ p ∈ U, W p) ≤ 567 at hWeight
    refine ⟨by omega, by omega, by omega, hNLo, hNHi, by omega, fun hc => (hClose hc).elim, ?_⟩
    intro hEq
    have hKCard : K.card = 3 := by omega
    rw [hKCard] at hBound
    have hKRem : K ⊆ S \ U := by
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨hKS hp, fun hpU => Finset.disjoint_left.mp hDisj hpU hp⟩
    have hKFull : K = S \ U := Finset.eq_of_subset_of_card_le hKRem (by
      rw [Finset.card_sdiff_of_subset hUS, hUCard, hKCard]
      omega)
    refine ⟨by omega, U, hUS, hUCard, hCatalog, ?_⟩
    intro p hp
    have hpK : p ∈ K := hKFull.symm ▸ hp
    exact (Finset.mem_filter.mp hpK).2

#print axioms core45_small_seed_count_ge_large_nonseed_count_through_1726
#print axioms core45_exterior_counts_through_1726

end OMA.Erdos1052Z11CountsThrough1726
