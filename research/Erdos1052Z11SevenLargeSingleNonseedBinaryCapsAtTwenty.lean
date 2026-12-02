import Erdos1052Z11SevenLargeSingleNonseedRankedBinary
import Erdos1052Z11SevenLargeSingleElevenNonseed

namespace OMA.Erdos1052Z11SevenLargeSingleNonseedBinaryCapsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeSingleNonseedRankedBinary
  (core45_single_nonseed_binary_lt_of_ranked_prefix)
open OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven
  (core45_seven_large_single_nonseed_binary_caps_at_low_eleven)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeSingleElevenNonseed
  (core45_seven_large_single_nonseed_needs_two_eleven_factors)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty
  (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty
  (core45_near_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty
  (core45_near_seven_large_small_seed_weight_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 80000

/-- The three possible binary-factor counts for a unique large nonseed
give explicit binary exponent caps in both close-prime profiles. -/
theorem core45_seven_large_single_nonseed_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 1 →
      (B.card = 2 ∨ B.card = 3 ∨ B.card = 4) ∧
      m ≤ (if B.card = 2 then 33250 else if B.card = 3 then 49278 else 57290) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        m ≤ (if B.card = 2 then 32934 else if B.card = 3 then 48798 else 56730)) := by
  intro P T G m e B N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  change m % 4 = 2 at hm4
  obtain ⟨_, hSize, hPartition, hB, _, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  change B.card + E.card + N.card = 7 at hPartition
  change 2 ≤ B.card at hB
  have hE : 2 ≤ E.card :=
    core45_seven_large_single_nonseed_needs_two_eleven_factors h hS hm4 he4 hb hCore hCount hG hN
  have hCases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
  obtain ⟨hLowClose, hLowFar⟩ :=
    core45_seven_large_single_nonseed_binary_caps_at_low_eleven h hS hm4 he4 hb hCore hCount hG hN
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
      m ≤ (if B.card = 2 then 32934 else if B.card = 3 then 48798 else 56730) := by
    by_cases he : e < 4590
    · have hLow : m ≤ 17366 := hLowFar hAbsent he
      rcases hCases with hCard | hCard | hCard <;> simp [hCard] <;> omega
    let L : ℕ := 1023 * 10 ^ 594
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 400 :=
      core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hSize.le
    obtain ⟨_, hK, hWeight, _⟩ :=
      core45_far_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1124 :=
      (Nat.le_add_right _ _).trans hWeight
    have hQ : L ^ 8 ≤ 11 ^ e :=
      (by decide +kernel : L ^ 8 ≤ (11 : ℕ) ^ 4590).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hHigh (k cut : ℕ) (hCard : B.card ≤ k + 1)
        (hPow : L ^ 8 < (2 : ℕ) ^ (cut - (385 + 1124))) (hCut : 5006 ≤ cut)
        (hBlock : 5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4))) :
        m < cut :=
      core45_single_nonseed_binary_lt_of_ranked_prefix h hS hm4 he4 hb hCore
        hCount hG hN hCard hProd hK hW (by decide +kernel) hQ hPow hCut hBlock
    rcases hCases with hCard | hCard | hCard
    · have hLt := hHigh 1 32938 (by omega) (by decide +kernel) (by decide) (by decide +kernel)
      simp [hCard]
      omega
    · have hLt := hHigh 2 48802 (by omega) (by decide +kernel) (by decide) (by decide +kernel)
      simp [hCard]
      omega
    · have hLt := hHigh 3 56734 (by omega) (by decide +kernel) (by decide) (by decide +kernel)
      simp [hCard]
      omega
  refine ⟨hCases, ?_, hFar⟩
  by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hNear
    by_cases he : e < 4634
    · have hLow : m ≤ 17646 := hLowClose he
      rcases hCases with hCard | hCard | hCard <;> simp [hCard] <;> omega
    let L : ℕ := 1023 * 10 ^ 600
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 406 :=
      core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    have hK : (∏ p ∈ K, p) ≤ 10 ^ 180 :=
      (core45_near_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG).2.1
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1254 :=
      (Nat.le_add_right _ _).trans (core45_near_seven_large_small_seed_weight_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount hG)
    have hQ : L ^ 8 ≤ 11 ^ e :=
      (by decide +kernel : L ^ 8 ≤ (11 : ℕ) ^ 4634).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hHigh (k cut : ℕ) (hCard : B.card ≤ k + 1)
        (hPow : L ^ 8 < (2 : ℕ) ^ (cut - (385 + 1254))) (hCut : 5006 ≤ cut)
        (hBlock : 5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4))) :
        m < cut :=
      core45_single_nonseed_binary_lt_of_ranked_prefix h hS hm4 he4 hb hCore
        hCount hG hN hCard hProd hK hW (by decide +kernel) hQ hPow hCut hBlock
    rcases hCases with hCard | hCard | hCard
    · have hLt := hHigh 1 33254 (by omega) (by decide +kernel) (by decide) (by decide +kernel)
      simp [hCard]
      omega
    · have hLt := hHigh 2 49282 (by omega) (by decide +kernel) (by decide) (by decide +kernel)
      simp [hCard]
      omega
    · have hLt := hHigh 3 57294 (by omega) (by decide +kernel) (by decide) (by decide +kernel)
      simp [hCard]
      omega
  · have hBound := hFar (fun c hc hcD => hNear ⟨c, hc, hcD⟩)
    rcases hCases with hCard | hCard | hCard <;> simp [hCard] at hBound ⊢ <;> omega

#print axioms core45_seven_large_single_nonseed_binary_caps_at_twenty

end OMA.Erdos1052Z11SevenLargeSingleNonseedBinaryCapsAtTwenty
