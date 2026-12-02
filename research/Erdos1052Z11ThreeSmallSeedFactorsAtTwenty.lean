import Erdos1052Z11TwoBinarySeedBudgetAtTwenty
import Erdos1052Z11TwoBinaryCasesUniformAtTwenty

namespace OMA.Erdos1052Z11ThreeSmallSeedFactorsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11TwoBinaryCasesUniformAtTwenty (core45_single_large_nonseed_two_binary_cases_at_twenty)
open OMA.Erdos1052Z11ElevenExponentAtLeast4282AtTwenty (core45_single_large_nonseed_eleven_ge_4282_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SmallSeedPackingInElevenRange (core45_small_seed_packing_in_eleven_range)
open OMA.Erdos1052Z11TwoBinarySeedBudgetAtTwenty (core45_two_binary_seed_budget_at_twenty)
open OMA.Erdos1052Z11EarlyBinaryBlockWeights (earlyBinaryWeightCap)
open OMA.Erdos1052Z11DividedLatticeData2974 (minimumLargeElevenWeightCap2974)

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000

def smallSeedCountPairs : List (ℕ × ℕ) :=
  [(1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (5, 0)]

private theorem seed_count_pair_mem {l j : ℕ} (hl : 1 ≤ l) (hSum : l + j ≤ 5)
    (hBudget : 939 ≤ earlyBinaryWeightCap l + minimumLargeElevenWeightCap2974 j) :
    (l, j) ∈ smallSeedCountPairs := by
  have hlHi : l ≤ 5 := by omega
  have hjHi : j ≤ 4 := by omega
  interval_cases l <;> interval_cases j <;>
    (first | omega | decide | norm_num [earlyBinaryWeightCap, minimumLargeElevenWeightCap2974] at hBudget)

/-- The seed count and successor weight sharpen the two binary cases
throughout the six-large one-nonseed profile. -/
theorem core45_three_small_seed_factors_at_twenty {n b : ℕ}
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
    let Y := (1 + 11 ^ e) / 122
    let L := S.filter (fun p => p ∣ X)
    let J := S.filter (fun p => p ∣ Y)
    let K := S.filter (fun p => p ∣ X ∨ p ∣ Y)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let W := ∑ p ∈ S, padicValNat 2 (p + 1)
    T.card ≤ 20 → G.card = 6 → N.card = 1 →
      (L.card, J.card) ∈ smallSeedCountPairs ∧ 3 ≤ K.card ∧ K.card ≤ 5 ∧
      (L.card = 1 → 3 ≤ J.card) ∧ W ≤ 609 ∧
        ∃ r, let w := padicValNat 2 (r + 1)
          N = {r} ∧ 4321 ≤ w ∧ w ≤ 4934 ∧ m = W + 384 + w := by
  intro P T S G m e X Y L J K N W hCount hG hOne
  have hm := (core45_single_large_nonseed_two_binary_cases_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne).1
  have heLo := core45_single_large_nonseed_eleven_ge_4282_at_twenty h hS hm4 he4 hb hCore
    hCount hG hOne
  have heHi := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).2.2
  obtain ⟨hBudget, hKLo, hL1, hW, r, hr, hw, hmEq⟩ :=
    core45_two_binary_seed_budget_at_twenty h hS hm4 he4 hb hCore heLo heHi hm hCount hG hOne
  have hmThree : m = 5314 ∨ m = 5318 ∨ m = 7522 := hm.imp id Or.inl
  obtain ⟨_, hKHi, hLLo, _, hK, _⟩ :=
    core45_small_seed_packing_in_eleven_range h hS hm4 he4 hb hCore heLo heHi hmThree hCount hG hOne
  change L.card + J.card = K.card at hK
  change K.card ≤ 5 at hKHi
  change 939 ≤ earlyBinaryWeightCap L.card + minimumLargeElevenWeightCap2974 J.card at hBudget
  change m = 5314 ∨ m = 5318 at hm
  change m = W + 384 + padicValNat 2 (r + 1) at hmEq
  exact ⟨seed_count_pair_mem hLLo (hK.trans_le hKHi) hBudget, hKLo, hKHi, hL1, hW,
    r, hr, hw, by omega, hmEq⟩

#print axioms core45_three_small_seed_factors_at_twenty

end OMA.Erdos1052Z11ThreeSmallSeedFactorsAtTwenty
