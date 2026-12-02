import Erdos1052Z11SevenLargeFourNonseedWeightRank
import Erdos1052Z11SevenLargeThreeNonseedsLowEleven

namespace OMA.Erdos1052Z11SevenLargeBinaryCapsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeFourNonseedWeightRank (core45_four_nonseed_binary_lt_of_weighted_ranks)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11SevenLargeHighElevenBinaryCaps
  (core45_seven_large_high_eleven_binary_caps_at_twenty sevenLargeHighElevenBinaryCap)
open OMA.Erdos1052Z11SevenLargeTwoNonseedsBinaryCapsAtTwenty
  (core45_seven_large_at_most_two_nonseeds_binary_caps_at_twenty)
open OMA.Erdos1052Z11SevenLargeThreeNonseedsLowEleven
  (core45_seven_large_three_nonseeds_binary_caps_at_twenty)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty
  (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty
  (core45_near_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty
  (core45_near_seven_large_small_seed_weight_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 80000

/-- Four large nonseeds and low eleven exponent give a binary exponent bound in both profiles. -/
theorem core45_seven_large_four_nonseeds_binary_caps_at_low_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 4 →
      (e < 4634 → m ≤ 55586) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 4590 → m ≤ 54890) := by
  intro P T G m e N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨_, hSize, _, _, _, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  have hY (cap ell : ℕ) (he : e ≤ cap)
      (hLimit : (1 + (11 : ℕ) ^ cap) / 122 < 2 ^ (ell + 1)) :
      Y < 2 ^ (ell + 1) :=
    (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1)).trans_lt hLimit
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : e < 4590) : m ≤ 54890 := by
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 400 :=
      core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hSize.le
    obtain ⟨_, hK, hWeight, _⟩ :=
      core45_far_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1124 := (Nat.le_add_right _ _).trans hWeight
    have hmLt : m < 54894 := core45_four_nonseed_binary_lt_of_weighted_ranks
      (L := 1023 * 10 ^ 594) (weightTwo := 23800) (weightThree := 27768) (weightFour := 29752)
      h hS hm4 he4 hb hCore hCount hG hN hProd hK hW
      (by decide +kernel) (by decide +kernel) (by decide)
      (hY 4586 15858 (by omega) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  have hNear (he : e < 4634) (hProd : (∏ p ∈ S, p) ≤ 10 ^ 406)
      (hK : (∏ p ∈ K, p) ≤ 10 ^ 180) (hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1254) :
      m ≤ 55586 := by
    have hmLt : m < 55590 := core45_four_nonseed_binary_lt_of_weighted_ranks
      (L := 1023 * 10 ^ 600) (weightTwo := 24039) (weightThree := 28047) (weightFour := 30051)
      h hS hm4 he4 hb hCore hCount hG hN hProd hK hW
      (by decide +kernel) (by decide +kernel) (by decide)
      (hY 4630 16010 (by omega) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    omega
  refine ⟨?_, hFar⟩
  intro he
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 406 :=
      core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    have hK : (∏ p ∈ K, p) ≤ 10 ^ 180 :=
      (core45_near_seven_large_small_seed_support_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount hG).2.1
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1254 :=
      (Nat.le_add_right _ _).trans (core45_near_seven_large_small_seed_weight_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount hG)
    exact hNear he hProd hK hW
  · have hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n := fun c hc hcD => hClose ⟨c, hc, hcD⟩
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 406 :=
      (core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hSize.le).trans (by decide +kernel)
    obtain ⟨_, hK, hWeight, _⟩ :=
      core45_far_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1254 :=
      ((Nat.le_add_right _ _).trans hWeight).trans (by decide)
    exact hNear he hProd hK hW

/-- Four large nonseeds have an unconditional binary exponent cap at seven large exteriors. -/
theorem core45_seven_large_four_nonseeds_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 4 →
      m ≤ 55586 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ 54890) := by
  intro P T G m e N hCount hG hN
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, _, hPart, hBLo, hELo, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 7 at hPart
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  have hB : B.card = 2 := by omega
  obtain ⟨hLow, hLowFar⟩ :=
    core45_seven_large_four_nonseeds_binary_caps_at_low_eleven h hS hm4 he4 hb hCore hCount hG hN
  obtain ⟨hHigh, hHighFar⟩ :=
    core45_seven_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore
      hCount hG (show 2 ≤ N.card by omega)
  refine ⟨?_, ?_⟩
  · by_cases he : e < 4634
    · exact hLow he
    · have hm : m ≤ sevenLargeHighElevenBinaryCap true N.card B.card := hHigh (by omega)
      simp [sevenLargeHighElevenBinaryCap, hN, hB] at hm
      omega
  · intro hAbsent
    by_cases he : e < 4590
    · exact hLowFar hAbsent he
    · have hm : m ≤ sevenLargeHighElevenBinaryCap false N.card B.card := hHighFar hAbsent (by omega)
      simp [sevenLargeHighElevenBinaryCap, hN, hB] at hm
      omega

/-- With at most twenty exteriors and exactly seven large ones, the binary exponent
is bounded uniformly over all eleven exponents and all nonseed counts. -/
theorem core45_seven_large_binary_caps_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 7 →
      m ≤ 57290 ∧ ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ 56730) := by
  intro P T G m hCount hG
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ n.factorization 11)
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  obtain ⟨_, _, _, _, _, _, _, hNHi⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change N.card ≤ 4 at hNHi
  rcases (show N.card ≤ 2 ∨ N.card = 3 ∨ N.card = 4 by omega) with hSmall | hThree | hFour
  · obtain ⟨hBCases, hNear, hFar⟩ :=
      core45_seven_large_at_most_two_nonseeds_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hSmall
    change B.card = 2 ∨ B.card = 3 ∨ B.card = 4 at hBCases
    refine ⟨hNear.trans ?_, fun hAbsent => (hFar hAbsent).trans ?_⟩
    · change (if B.card = 2 then 33250 else if B.card = 3 then 49278 else 57290) ≤ 57290
      rcases hBCases with hB | hB | hB <;> simp [hB]
    · change (if B.card = 2 then 32934 else if B.card = 3 then 48798 else 56730) ≤ 56730
      rcases hBCases with hB | hB | hB <;> simp [hB]
  · obtain ⟨hBCases, hNear, hFar⟩ :=
      core45_seven_large_three_nonseeds_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hThree
    change B.card = 2 ∨ B.card = 3 at hBCases
    refine ⟨hNear.trans ?_, fun hAbsent => (hFar hAbsent).trans ?_⟩
    · change (if B.card = 2 then 35310 else 49278) ≤ 57290
      rcases hBCases with hB | hB <;> simp [hB]
    · change (if B.card = 2 then 34746 else 48798) ≤ 56730
      rcases hBCases with hB | hB <;> simp [hB]
  · obtain ⟨hNear, hFar⟩ :=
      core45_seven_large_four_nonseeds_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hFour
    exact ⟨hNear.trans (by decide), fun hAbsent => (hFar hAbsent).trans (by decide)⟩

#print axioms core45_seven_large_four_nonseeds_binary_caps_at_low_eleven
#print axioms core45_seven_large_four_nonseeds_binary_caps_at_twenty
#print axioms core45_seven_large_binary_caps_at_twenty

end OMA.Erdos1052Z11SevenLargeBinaryCapsAtTwenty
