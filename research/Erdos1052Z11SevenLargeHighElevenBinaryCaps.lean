import Erdos1052Z11SevenLargeNonseedWeightRank
import Erdos1052Z11SevenLargeSingleNonseedBinaryCapsAtTwenty

namespace OMA.Erdos1052Z11SevenLargeHighElevenBinaryCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11SevenLargeNonseedWeightRank (core45_nonseed_binary_lt_of_weighted_ranks)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_seven_large_at_twenty_seed_counts)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedSupportAtTwenty (core45_near_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty (core45_near_seven_large_small_seed_weight_at_twenty)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_small_product_of_card)
open OMA.Erdos1052Z11NearSmallProductOfSevenLarge (core45_near_small_product_of_seven_large_at_twenty)

open OMA.Erdos1052Z11SevenLargeSingleNonseedBinaryCapsAtTwenty
  (core45_seven_large_single_nonseed_binary_caps_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 80000

/-- The binary exponent ceilings indexed by the counts of large nonseeds and
large binary seed factors. The absent profile has the smaller ceiling. -/
def sevenLargeHighElevenBinaryCap (close : Bool) : ℕ → ℕ → ℕ
  | 2, 2 => if close then 33250 else 32934
  | 2, 3 => if close then 49278 else 48798
  | 2, 4 => if close then 57290 else 56730
  | 3, 2 => if close then 34238 else 33746
  | 3, 3 => if close then 49278 else 48798
  | 4, 2 => if close then 39582 else 39038
  | _, _ => 0

/-- With at least two large nonseeds and high eleven exponent, the bound on
the binary exponent depends on the counts of large binary factors and nonseeds. -/
theorem core45_seven_large_high_eleven_binary_caps_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 7 → 2 ≤ N.card →
      (4634 ≤ e → m ≤ sevenLargeHighElevenBinaryCap true N.card B.card) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) →
        4590 ≤ e → m ≤ sevenLargeHighElevenBinaryCap false N.card B.card) := by
  intro P T G m e B N hCount hG hNLo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  change m % 4 = 2 at hm4
  obtain ⟨_, hSize, hPartition, hB, hE, _, _, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change S.card = 13 at hSize
  change B.card + E.card + N.card = 7 at hPartition
  change 2 ≤ B.card at hB
  change 1 ≤ E.card at hE
  have hCases :
      (N.card = 2 ∧ B.card = 2) ∨ (N.card = 2 ∧ B.card = 3) ∨
      (N.card = 2 ∧ B.card = 4) ∨ (N.card = 3 ∧ B.card = 2) ∨
      (N.card = 3 ∧ B.card = 3) ∨ (N.card = 4 ∧ B.card = 2) := by omega
  have hFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) (he : 4590 ≤ e) :
      m ≤ sevenLargeHighElevenBinaryCap false N.card B.card := by
    let L : ℕ := 1023 * 10 ^ 594
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 400 :=
      core45_far_small_product_of_card h hS hm4 he4 hb hCore hAbsent 13 hSize.le
    obtain ⟨_, hK, hWeight, _⟩ :=
      core45_far_seven_large_small_seed_support_at_twenty h hS hm4 he4 hb hCore hAbsent hCount hG
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1124 :=
      (Nat.le_add_right _ _).trans hWeight
    have hQ : L ^ 8 ≤ 11 ^ e :=
      (by decide +kernel : L ^ 8 ≤ (11 : ℕ) ^ 4590).trans
        (Nat.pow_le_pow_right (by decide) he)
    have hHigh (j k cut full rest : ℕ) (hj : N.card = j) (hk : B.card ≤ k + 1)
        (hTwo : L ^ 8 ≤ (2 : ℕ) ^ cut) (hCut : 5006 ≤ cut)
        (hFullPower : 2 ^ j * L ^ (16 - 2 ^ (4 - j)) < 2 ^ (full + 1))
        (hRestPower : 2 ^ (j - 1) * L ^ (16 - 2 ^ (4 - (j - 1))) < 2 ^ (rest + 1))
        (hMass : 386 - j + 1124 + full < cut)
        (hHeavy : 386 - j + 1124 + rest + (cut / 4 + 6) ≤ cut)
        (hBlock : 5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4))) :
        m < cut :=
      core45_nonseed_binary_lt_of_weighted_ranks h hS hm4 he4 hb hCore
        hG hj hk hProd hK hW (by decide +kernel) hQ hTwo hCut
        hFullPower hRestPower hMass hHeavy hBlock
    rcases hCases with ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩
    · have hLt := hHigh 2 1 32938 23800 15866 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 2 2 48802 23800 15866 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 2 3 56734 23800 15866 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 3 1 33750 27768 23800 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 3 2 48802 27768 23800 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 4 1 39042 29752 27768 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
  refine ⟨?_, hFar⟩
  intro he
  by_cases hClose : ∃ c ∈ closePrimes, c ∣ n
  · obtain ⟨c, hc, hcD⟩ := hClose
    let L : ℕ := 1023 * 10 ^ 600
    have hProd : (∏ p ∈ S, p) ≤ 10 ^ 406 :=
      core45_near_small_product_of_seven_large_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG
    have hK : (∏ p ∈ K, p) ≤ 10 ^ 180 :=
      (core45_near_seven_large_small_seed_support_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount hG).2.1
    have hW : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ 1254 :=
      (Nat.le_add_right _ _).trans (core45_near_seven_large_small_seed_weight_at_twenty
        h hS hm4 he4 hb hCore hc hcD hCount hG)
    have hQ : L ^ 8 ≤ 11 ^ e :=
      (by decide +kernel : L ^ 8 ≤ (11 : ℕ) ^ 4634).trans
        (Nat.pow_le_pow_right (by decide) he)
    have hHigh (j k cut full rest : ℕ) (hj : N.card = j) (hk : B.card ≤ k + 1)
        (hTwo : L ^ 8 ≤ (2 : ℕ) ^ cut) (hCut : 5006 ≤ cut)
        (hFullPower : 2 ^ j * L ^ (16 - 2 ^ (4 - j)) < 2 ^ (full + 1))
        (hRestPower : 2 ^ (j - 1) * L ^ (16 - 2 ^ (4 - (j - 1))) < 2 ^ (rest + 1))
        (hMass : 386 - j + 1254 + full < cut)
        (hHeavy : 386 - j + 1254 + rest + (cut / 4 + 6) ≤ cut)
        (hBlock : 5 * (10 ^ 180 * L ^ (16 - 2 ^ (4 - k))) < 2 ^ (2 * (cut / 4))) :
        m < cut :=
      core45_nonseed_binary_lt_of_weighted_ranks h hS hm4 he4 hb hCore
        hG hj hk hProd hK hW (by decide +kernel) hQ hTwo hCut
        hFullPower hRestPower hMass hHeavy hBlock
    rcases hCases with ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩
    · have hLt := hHigh 2 1 33254 24039 16026 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 2 2 49282 24039 16026 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 2 3 57294 24039 16026 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 3 1 34242 28047 24039 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 3 2 49282 28047 24039 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
    · have hLt := hHigh 4 1 39586 30051 28047 hj (by omega)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
        (by decide) (by decide) (by decide +kernel)
      simp [sevenLargeHighElevenBinaryCap, hj, hk]
      omega
  · have hBound := hFar (fun c hc hcD => hClose ⟨c, hc, hcD⟩) (by omega)
    rcases hCases with ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ | ⟨hj, hk⟩ <;>
      simp [sevenLargeHighElevenBinaryCap, hj, hk] at hBound ⊢ <;> omega

/-- The high-eleven bound holds for all large nonseed counts at seven large exteriors. -/
theorem core45_seven_large_binary_le_of_high_eleven_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 7 → (4634 ≤ e → m ≤ 57290) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → 4590 ≤ e → m ≤ 56730) := by
  intro P T G m e hCount hG
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  obtain ⟨_, _, _, _, _, _, hNPos, _⟩ :=
    core45_seven_large_at_twenty_seed_counts h hS hm4 he4 hb hCore hCount hG
  change 1 ≤ N.card at hNPos
  by_cases hN : N.card = 1
  · obtain ⟨_, hNear, hFar⟩ :=
      core45_seven_large_single_nonseed_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hN
    refine ⟨fun _ => hNear.trans ?_, fun hAbsent _ => (hFar hAbsent).trans ?_⟩
    · change (if B.card = 2 then 33250 else if B.card = 3 then 49278 else 57290) ≤ 57290
      by_cases hB : B.card = 2 <;> by_cases hC : B.card = 3 <;> simp [hB, hC]
    · change (if B.card = 2 then 32934 else if B.card = 3 then 48798 else 56730) ≤ 56730
      by_cases hB : B.card = 2 <;> by_cases hC : B.card = 3 <;> simp [hB, hC]
  · obtain ⟨hNear, hFar⟩ := core45_seven_large_high_eleven_binary_caps_at_twenty
      h hS hm4 he4 hb hCore hCount hG (show 2 ≤ N.card by omega)
    refine ⟨fun he => (hNear he).trans ?_, fun hAbsent he => (hFar hAbsent he).trans ?_⟩
    · unfold sevenLargeHighElevenBinaryCap
      split <;> decide
    · unfold sevenLargeHighElevenBinaryCap
      split <;> decide

#print axioms core45_seven_large_high_eleven_binary_caps_at_twenty
#print axioms core45_seven_large_binary_le_of_high_eleven_at_twenty

end OMA.Erdos1052Z11SevenLargeHighElevenBinaryCaps
