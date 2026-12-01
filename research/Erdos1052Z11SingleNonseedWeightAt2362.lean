import Erdos1052Z11ElevenPrefixAt2362
import Erdos1052Z11SixLargeCasesBelow2764
import Erdos1052Z11CountsThrough1726
import Erdos1052Z11SixLargeNonseedBudget
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SingleNonseedWeightAt2362

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SixLargeCasesBelow2764 (core45_exponent_cases_below_2764_at_six_large)
open OMA.Erdos1052Z11NonseedWeightsThrough2558 (core45_single_large_nonseed_at_2362)
open OMA.Erdos1052Z11SeedIndexDataThrough1726 (binaryHalvesThrough1726)
open OMA.Erdos1052Z11CompositeSeedBlocksThrough1726 (binary_sophie_composite_blocks_through_1726)
open OMA.Erdos1052Z11ElevenPrefixAt2362
  (eleven_seed_composite_at_2362 near_prefix_prime_not_dvd_eleven_at_2362
    far_prefix_prime_not_dvd_eleven_at_2362)
open OMA.Erdos1052Z11SmallSeedPrimePacking (small_seed_count_ge_large_nonseed_count)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11NearExcludeFiveLargeAtEighteen (core45_six_large_at_eighteen)
open OMA.Erdos1052Z11ExteriorBinaryBudget (binary_weight_of_even_seed)
open OMA.Erdos1052Z11NearTenPrefixValuationBounds (core45_near_ten_small_prefix_weight_le_726)
open OMA.Erdos1052Z11FarNineSmallPrefixWeight (core45_far_nine_small_prefix_weight)
open OMA.Erdos1052Z11NearPrefixSeedsThrough1726 (near_prefix_prime_not_dvd_binary_through_1726)
open OMA.Erdos1052Z11FarPrefixSeedsThrough1726 (far_prefix_prime_not_dvd_binary_through_1726)
open OMA.Erdos1052Z11SixLargeNonseedBudget (core45_six_large_nonseed_budget_of_small_weight)
open private small_weight_of_disjoint_prefix_and_seed from Erdos1052Z11CountsThrough1726

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 6000

/-- With eleven exponent 2362 and one large prime outside both seeds, the
small exterior weights force at least 4054 binary factors in its successor. -/
theorem core45_large_nonseed_weight_ge_4054_at_2362 {n b r : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (he : n.factorization 11 = 2362) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let N := G.filter (fun p => (¬ p ∣ 2 ^ padicValNat 2 n + 1) ∧
      (¬ p ∣ 1 + 11 ^ n.factorization 11))
    T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → r ∈ N → 4054 ≤ padicValNat 2 (r + 1) := by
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
  change T.card ≤ 18 → G.card ≤ 6 → N.card = 1 → r ∈ N → 4054 ≤ W r
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  change e = 2362 at he
  intro hCount hG hNCard hr
  obtain ⟨_, hmLo, _, _, hmCases, _⟩ := core45_exponent_cases_below_2764_at_six_large
    h hS hm4 he4 hb hCore (by change e < 2764; omega) hCount hG
  have hmSmall : m = 5314 ∨ m = 5318 := hmCases hNCard
  have hmEq : 2 * s = m := by dsimp only [s]; omega
  have hsTwo : s = 2657 ∨ s = 2659 := by dsimp only [s]; omega
  have hsCases : s ∈ binaryHalvesThrough1726 := by
    rcases hsTwo with hs | hs <;> rw [hs] <;> decide +kernel
  obtain ⟨A, B, hAB, hALo, hBLo, hNA, hNB⟩ := binary_sophie_composite_blocks_through_1726 hsCases
  have hX : A * B = X := by dsimp only [X]; rwa [← hmEq]
  have hYComp : 1 < Y ∧ ¬ Y.Prime := by
    dsimp only [Y]
    rw [he]
    exact eleven_seed_composite_at_2362
  have hXY : X * Y ∣ ∏ p ∈ T, p := (core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore).1
  have hBlocks : A * B * Y ∣ ∏ p ∈ T, p := hX.symm ▸ hXY
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp hp).1))
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_binary_seed hm4
  have h122 : 122 ∣ 1 + 11 ^ e := by rw [he]; decide +kernel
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
  have hKOne : 1 ≤ K.card := by
    have hOne : (1 : ℕ) ≤ 10 ^ 361 := by decide +kernel
    have hPack := small_seed_count_ge_large_nonseed_count hPrime hBlocks
      (hOne.trans_lt hALo) (hOne.trans_lt hBLo) hYComp.1 hNA hNB hYComp.2 hG
    have hLower := (Finset.card_le_card hNSub).trans (hPack.trans (Finset.card_le_card hKSub))
    exact hNCard ▸ hLower
  have hGLo : 6 ≤ G.card := core45_six_large_at_eighteen h hS hm4 he4 hb hCore hCount
  have hPart : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hSize : S.card ≤ 12 := by omega
  have hCut (p : ℕ) (hp : p ∈ S) : p ≤ 10 ^ 45 := (Finset.mem_filter.mp hp).2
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
  have hPrefixBound {U : Finset ℕ} (hUS : U ⊆ S)
      (hNo : ∀ p ∈ U, (¬ p ∣ X) ∧ (¬ p ∣ Y)) : U.card + K.card ≤ 12 ∧
        (∑ p ∈ S, W p) ≤ (∑ p ∈ U, W p) + K.card + (12 - (U.card + K.card)) * 149 := by
    have hDisj : Disjoint U K := Finset.disjoint_left.mpr fun p hpU hpK =>
      (Finset.mem_filter.mp hpK).2.elim (hNo p hpU).1 (hNo p hpU).2
    have hCard := Finset.card_le_card (Finset.union_subset hUS hKS)
    rw [Finset.card_union_of_disjoint hDisj] at hCard
    exact ⟨hCard.trans hSize, small_weight_of_disjoint_prefix_and_seed hSize hCut hUS hKS hDisj hKWeight⟩
  have hSmall : (∑ p ∈ S, W p) ≤ 876 := by
    by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
    · obtain ⟨c, hc, hcDvd⟩ := hClose
      obtain ⟨U, hUS, hUCard, hWeight, hCatalog⟩ :=
        core45_near_ten_small_prefix_weight_le_726 h hS hm4 he4 hb hCore hc hcDvd hCount
      change U ⊆ S at hUS
      have hNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
        constructor
        · dsimp only [X]
          rw [← hmEq]
          exact near_prefix_prime_not_dvd_binary_through_1726 (hCatalog p hp) hsCases
            (hPrime p (Finset.mem_filter.mp (hUS hp)).1)
        · dsimp only [Y]
          rw [he]
          exact near_prefix_prime_not_dvd_eleven_at_2362 (hCatalog p hp)
      obtain ⟨hCard, hBound⟩ := hPrefixBound hUS hNo
      rw [hUCard] at hCard hBound
      change (∑ p ∈ U, W p) ≤ 726 at hWeight
      omega
    · obtain ⟨U, hUS, hUCard, hWeight, hCatalog⟩ :=
        core45_far_nine_small_prefix_weight h hS hm4 he4 hb hCore
          (fun c hc hcDvd => hClose ⟨c, hc, hcDvd⟩)
      change U ⊆ S at hUS
      have hNo (p : ℕ) (hp : p ∈ U) : (¬ p ∣ X) ∧ (¬ p ∣ Y) := by
        constructor
        · dsimp only [X]
          rw [← hmEq]
          exact far_prefix_prime_not_dvd_binary_through_1726 (hCatalog p hp) hsCases
            (hPrime p (Finset.mem_filter.mp (hUS hp)).1)
        · dsimp only [Y]
          rw [he]
          exact far_prefix_prime_not_dvd_eleven_at_2362 (hCatalog p hp)
      obtain ⟨hCard, hBound⟩ := hPrefixBound hUS hNo
      rw [hUCard] at hCard hBound
      change (∑ p ∈ U, W p) ≤ 567 at hWeight
      have hFarBound : (∑ p ∈ S, W p) ≤ 866 := by omega
      exact hFarBound.trans (by decide)
  obtain ⟨r', hrEq, _, y, hyG, _, _, hyY, hyNotB⟩ :=
    core45_single_large_nonseed_at_2362 h hS hm4 he4 hb hCore he hmLo hCount hG hNCard
  change N = {r'} at hrEq
  have hrSame : r = r' := by simpa only [hrEq, Finset.mem_singleton] using hr
  obtain ⟨_, _, hBudget⟩ := core45_six_large_nonseed_budget_of_small_weight (B := 876)
    h hS hm4 he4 hb hCore hCount hG hyG (hyY.trans (Nat.div_dvd_of_dvd h122)) hyNotB hSmall
  change m ≤ (379 + 876 + 5) + ∑ p ∈ N, W p at hBudget
  rw [hrEq, Finset.sum_singleton, ← hrSame] at hBudget
  change 5314 ≤ m at hmLo
  omega

end OMA.Erdos1052Z11SingleNonseedWeightAt2362
