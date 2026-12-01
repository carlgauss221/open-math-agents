import Erdos1052Z11FarNineWeight361AtTwenty
import Erdos1052Z11NearTenPrefixWeight488
import Erdos1052Z11FarSixLargeSmallBinaryWeight

namespace OMA.Erdos1052Z11SmallBinaryWeight1020AtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11FarNineWeight361AtTwenty (core45_far_nine_small_prefix_weight_le_361_at_twenty)
open OMA.Erdos1052Z11NearTenPrefixWeight488 (core45_near_ten_small_prefix_weight_le_488)
open OMA.Erdos1052Z11FarSixLargeSmallBinaryWeight (core45_small_subset_binary_weight_le)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

/-- Six large exteriors cap the complete small binary weight by 1020.
In a distant profile the bound is 1019. -/
theorem core45_six_large_small_weight_le_1020_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → W ≤ 1020 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → W ≤ 1019) := by
  intro P T S G W hCount hG
  let sw (p : ℕ) := padicValNat 2 (p + 1)
  have hPartition : S.card + G.card = T.card := by
    simpa only [S, G, not_le] using
      Finset.card_filter_add_card_filter_not (s := T) (fun p => p ≤ (10 : ℕ) ^ 45)
  have hLift {U : Finset ℕ} (hUS : U ⊆ S) :
      W ≤ (∑ p ∈ U, sw p) + 126 * (14 - U.card) + 28 := by
    have hRestCount : (S \ U).card + U.card = S.card := Finset.card_sdiff_add_card_eq_card hUS
    have hRest := core45_small_subset_binary_weight_le h hS hm4 he4 hb hCore
      (show S \ U ⊆ S from Finset.sdiff_subset)
    change (∑ p ∈ S \ U, sw p) ≤ 126 * (S \ U).card + 28 at hRest
    have hSum : (∑ p ∈ S \ U, sw p) + (∑ p ∈ U, sw p) = W := Finset.sum_sdiff hUS
    omega
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : W ≤ 1019 := by
    obtain ⟨U, hUS, hUC, hUW, _⟩ := core45_far_nine_small_prefix_weight_le_361_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG
    have hFull := hLift hUS
    change (∑ p ∈ U, sw p) ≤ 361 at hUW
    omega
  refine ⟨?_, hFar⟩
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    obtain ⟨A, hAS, hAC, _, _, z, hz, _, hUW⟩ := core45_near_ten_small_prefix_weight_le_488
      h hS hm4 he4 hb hCore hc hcD hCount hG
    obtain ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
    have hUCard : (insert z A).card = 10 := by rw [Finset.card_insert_of_notMem hzA, hAC]
    have hFull := hLift (Finset.insert_subset hzS hAS)
    change (∑ p ∈ insert z A, sw p) ≤ 488 at hUW
    omega
  · exact (hFar (fun c hc hcD => hNear ⟨c, hc, hcD⟩)).trans (by decide)

#print axioms core45_six_large_small_weight_le_1020_at_twenty

end OMA.Erdos1052Z11SmallBinaryWeight1020AtTwenty
