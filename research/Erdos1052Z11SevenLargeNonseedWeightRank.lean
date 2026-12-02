import Erdos1052Z11SevenLargeSingleNonseedRankedBinary
import Erdos1052Z11TwoNonbinaryOutsideOrderedPrefix
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenLargeNonseedWeightRank

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeSingleNonseedRankedBinary (core45_binary_lt_of_ranked_prefix_of_depth)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers (high_weight_nonseed_supplier_not_binary)
open OMA.Erdos1052Z11TwoNonbinaryOutsideOrderedPrefix (two_nonbinary_outside_of_weighted_ordered_prefix)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- A ranked prefix controls the weight of its nonseeds. A sufficiently
large remaining weight forces two nonbinary exteriors beyond the prefix. -/
theorem core45_nonseed_binary_lt_of_weighted_ranks_of_depth
    {n b M L k j smallWeight fullWeight restWeight cut d smallSeedBound : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    let offset := 382 + d - j + smallWeight
    G.card = d + 3 → N.card = j → B.card ≤ k + 1 →
    (∏ p ∈ S, p) ≤ M → (∏ p ∈ K, p) ≤ smallSeedBound →
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight →
    2 * (2 ^ (d + 5) - 1) * (10 ^ 194 * M) < L →
    L ^ (2 ^ (d - 1)) ≤ 11 ^ e → L ^ (2 ^ (d - 1)) ≤ (2 : ℕ) ^ cut → 5006 ≤ cut →
    2 ^ j * L ^ (2 ^ d - 2 ^ (d - j)) < 2 ^ (fullWeight + 1) →
    2 ^ (j - 1) * L ^ (2 ^ d - 2 ^ (d - (j - 1))) < 2 ^ (restWeight + 1) →
    offset + fullWeight < cut → offset + restWeight + (cut / 4 + 6) ≤ cut →
    5 * (smallSeedBound * L ^ (2 ^ d - 2 ^ (d - k))) < 2 ^ (2 * (cut / 4)) →
    m < cut := by
  intro P T S G m e X B N K offset hG hN hB hSProd hKProd hSmall hScale hQCut hTwoCut hCutLo
    hFullPower hRestPower hFull hHeavy hBlock
  let w (p : ℕ) := padicValNat 2 (p + 1)
  have hNG : N ⊆ G := Finset.filter_subset _ _
  have hj : j ≤ d + 3 := hN ▸ hG ▸ Finset.card_le_card hNG
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))
  have hRaw : X ∣ 2 ^ m + 1 := Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)
  have hNotB (r : ℕ) (hr : r ∈ N) : r ∉ B := fun hrB =>
    (Finset.mem_filter.mp hr).2.1 ((Finset.mem_filter.mp hrB).2.trans hRaw)
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hWeight
  change (∑ p ∈ S, w p) ≤ smallWeight at hSmall
  have hBudget : m ≤ offset + ∑ p ∈ N, w p := by
    dsimp only [offset]
    omega
  refine core45_binary_lt_of_ranked_prefix_of_depth (d := d) (smallSeedBound := smallSeedBound)
    h hS hm4 he4 hb hCore hG hB hSProd hKProd hScale hQCut hTwoCut hCutLo hBlock ?_
  intro U _ _ hUOrder hUProducts hm
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hInside (V : Finset ℕ) (hVU : V ⊆ U) (hVG : V ⊆ G) (a weight : ℕ)
      (hCard : V.card ≤ a) (hCut : 2 ^ a * L ^ (2 ^ d - 2 ^ (d - a)) < 2 ^ (weight + 1)) :
      (∑ p ∈ V, w p) ≤ weight := by
    have hProd : (∏ p ∈ V, p) ≤ L ^ (2 ^ d - 2 ^ (d - a)) :=
      (hUProducts V hVU).trans (Nat.pow_le_pow_right hL
        (Nat.sub_le_sub_left (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) (2 ^ d)))
    exact small_successor_sum_le hCard (fun p hp => (hPrime p (hVG hp)).pos) hProd hCut
  refine two_nonbinary_outside_of_weighted_ordered_prefix w hNG hNotB hUOrder hBudget hm hFull hHeavy ?_ ?_ ?_
  · exact fun hNU => hInside N hNU hNG j fullWeight hN.le hFullPower
  · intro hOne
    have hCards := Finset.card_sdiff_add_card_inter N U
    rw [hOne, hN] at hCards
    exact hInside (N ∩ U) Finset.inter_subset_right (Finset.inter_subset_left.trans hNG)
      (j - 1) restWeight (by omega) hRestPower
  · intro r hr hrHeavy
    obtain ⟨q, hqG, hAfter, hrDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hr
    refine ⟨q, hqG, by omega, fun hqB => ?_⟩
    have hExcluded := high_weight_nonseed_supplier_not_binary hm4 (hCutLo.trans hm)
      (hPrime r (hNG hr)).pos (hPrime q hqG) hrDvd hrHeavy
    exact hExcluded ((Finset.mem_filter.mp hqB).2.trans hRaw)

/-- The weighted rank estimate specialized to four ranks. -/
theorem core45_nonseed_binary_lt_of_weighted_ranks
    {n b M L k j smallWeight fullWeight restWeight cut : ℕ}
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
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun p => p ∣ X)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
    let offset := 386 - j + smallWeight
    G.card = 7 → N.card = j → B.card ≤ k + 1 →
    (∏ p ∈ S, p) ≤ M → (∏ p ∈ K, p) ≤ 10 ^ 180 →
    (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight →
    1022 * (10 ^ 194 * M) < L → L ^ 8 ≤ 11 ^ e → L ^ 8 ≤ (2 : ℕ) ^ cut → 5006 ≤ cut →
    2 ^ j * L ^ (16 - 2 ^ (4 - j)) < 2 ^ (fullWeight + 1) →
    2 ^ (j - 1) * L ^ (16 - 2 ^ (4 - (j - 1))) < 2 ^ (restWeight + 1) →
    offset + fullWeight < cut → offset + restWeight + (cut / 4 + 6) ≤ cut →
    5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4)) →
    m < cut := by
  intro P T S G m e X B N K offset hG hN hB hSProd hKProd hSmall hScale hQCut hTwoCut hCutLo
    hFullPower hRestPower hFull hHeavy hBlock
  exact core45_nonseed_binary_lt_of_weighted_ranks_of_depth (d := 4) (smallSeedBound := 10 ^ 180)
    h hS hm4 he4 hb hCore hG hN hB hSProd hKProd hSmall hScale hQCut hTwoCut hCutLo
      hFullPower hRestPower hFull hHeavy hBlock

#print axioms core45_nonseed_binary_lt_of_weighted_ranks_of_depth
#print axioms core45_nonseed_binary_lt_of_weighted_ranks

end OMA.Erdos1052Z11SevenLargeNonseedWeightRank
