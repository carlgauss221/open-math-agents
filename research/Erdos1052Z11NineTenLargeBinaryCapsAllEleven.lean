import Erdos1052Z11NineTenLargeSingleNonseed
import Erdos1052Z11NineTenLargeBinaryConstants
import Erdos1052Z11AtMostThreeNonseedLowElevenBinaryBound
import Erdos1052Z11SevenLargeNonseedWeightRank
import Erdos1052Z11SevenLargeFourNonseedWeightRank
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11AtMostTenLargeAtTwenty (core45_nine_or_ten_large_profiles_at_twenty)
open OMA.Erdos1052Z11SevenLargeBinaryBoundAtTwenty (core45_at_twenty_seed_counts_of_six_large)
open OMA.Erdos1052Z11NineTenLargeSingleNonseed (core45_nine_ten_large_binary_factor_count_at_twenty)
open OMA.Erdos1052Z11SevenLargeNonseedWeightRank (core45_nonseed_binary_lt_of_weighted_ranks_of_depth)
open OMA.Erdos1052Z11SevenLargeFourNonseedWeightRank (core45_many_nonseed_binary_lt_of_weighted_ranks_of_depth)
open OMA.Erdos1052Z11AtMostThreeNonseedLowElevenBinaryBound
  (core45_binary_le_of_at_most_three_nonseeds_and_low_eleven)
open OMA.Erdos1052Z11NineTenLargeElevenExponentConstants (nineTenLargeSmallExponent nineTenLargeRankScale)
open OMA.Erdos1052Z11NineTenLargeBinaryConstants
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

private theorem rank_product_mono {L d i j : ℕ} (hL : 0 < L) (hIJ : i ≤ j) :
    2 ^ i * L ^ (2 ^ d - 2 ^ (d - i)) ≤ 2 ^ j * L ^ (2 ^ d - 2 ^ (d - j)) :=
  Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hIJ)
    (Nat.pow_le_pow_right hL (Nat.sub_le_sub_left
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_left hIJ d)) (2 ^ d)))

/-- Ranked exterior prefixes bound the binary exponent
even when the eleven denominator belongs to the mixed prefix. -/
private theorem binary_cap_of_small_product (close : Bool) {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → 9 ≤ G.card → (∏ p ∈ S, p) ≤ 10 ^ nineTenLargeSmallExponent close G.card →
      m ≤ nineTenLargeBinaryCut close G.card - 4 := by
  intro P T S G m hCount hG hProd
  let e := n.factorization 11
  let g := G.card
  let d := g - 3
  let k := g - 4
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let j := N.card
  let M : ℕ := 10 ^ nineTenLargeSmallExponent close g
  let L := nineTenLargeRankScale close g
  let e0 := nineTenLargeHighElevenLower close g
  let cut := nineTenLargeBinaryCut close g
  let small := nineTenLargeBinarySmallWeight close g
  let ell := nineTenLargeElevenTailLog close g
  let full := nineTenLargeFullWeight close g
  let rest := nineTenLargeRestWeight close g
  let two := nineTenLargeTwoWeight close g
  let offset := 378 + g + small
  obtain ⟨_, hProfile, hSSize, _, _⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, hPart, hBLo, hELo, hNLo⟩ :=
    core45_at_twenty_seed_counts_of_six_large h hS hm4 he4 hb hCore hCount
      (show 6 ≤ G.card by omega)
  have hB := (core45_nine_ten_large_binary_factor_count_at_twenty h hS hm4 he4 hb hCore hCount hG).2
  change g = 9 ∨ g = 10 at hProfile
  change S.card = 20 - g at hSSize
  change B.card + E.card + j = g at hPart
  change 2 ≤ B.card at hBLo
  change 1 ≤ E.card at hELo
  change 1 ≤ j at hNLo
  change B.card ≤ d at hB
  have hj : j ≤ d := by dsimp only [d]; omega
  have hDepth : 1 ≤ d := by dsimp only [d]; omega
  have hGDepth : G.card = d + 3 := by dsimp only [d, g]; omega
  have hBlockCount : B.card ≤ k + 1 := by dsimp only [d, k] at hB ⊢; omega
  obtain ⟨hScale, hSmall, hQPow, hYPow, hTwoPow, hCutLo, hFullRank, hRestRank, hTwoRank,
    hZero, hOneBin, hOneEleven, hTwoBin, hTwoEleven, hBlock, hCutMod, hE0Mod, hE0Hi, hSmallHi, hCutHi⟩ :=
    nine_ten_large_binary_parameters close hProfile
  change (∏ p ∈ S, p) ≤ M at hProd
  have hPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hWS : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ small :=
    small_successor_sum_le (size := 20 - g) hSSize.le hPos hProd hSmall
  have hKProd : (∏ p ∈ K, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => hPos p hp)).trans hProd
  have hL : 0 < L := (Nat.zero_le _).trans_lt hScale
  have hF : 2 ^ j * L ^ (2 ^ d - 2 ^ (d - j)) < 2 ^ (full + 1) :=
    (rank_product_mono hL hj).trans_lt hFullRank
  have hR : 2 ^ (j - 1) * L ^ (2 ^ d - 2 ^ (d - (j - 1))) < 2 ^ (rest + 1) :=
    (rank_product_mono hL (Nat.sub_le_sub_right hj 1)).trans_lt hRestRank
  have hT : 2 ^ (j - 2) * L ^ (2 ^ d - 2 ^ (d - (j - 2))) < 2 ^ (two + 1) :=
    (rank_product_mono hL (Nat.sub_le_sub_right hj 2)).trans_lt hTwoRank
  have hOffsetHigh : 382 + d - j + small ≤ offset := by
    dsimp only [offset, d]
    omega
  let lowOffset := 379 + (G.card - j) + small
  have hOffsetLow : lowOffset ≤ offset := by
    change 379 + (g - j) + small ≤ offset
    dsimp only [offset]
    omega
  have hDSub : d - k = 1 := by dsimp only [d, k]; omega
  have hBlockUse : 5 * (M * L ^ (2 ^ d - 2 ^ (d - k))) < 2 ^ (2 * (cut / 4)) := by
    simpa only [hDSub, pow_one] using hBlock
  have hmCut : m < cut := by
    by_cases he : e0 ≤ e
    · have hQ : L ^ (2 ^ (d - 1)) ≤ (11 : ℕ) ^ e :=
        hQPow.trans (Nat.pow_le_pow_right (by decide) he)
      have hZeroHigh : 382 + d - j + small + full < cut :=
        (Nat.add_le_add_right hOffsetHigh _).trans_lt hZero
      have hOneHigh : 382 + d - j + small + rest + (cut / 4 + 6) ≤ cut :=
        (Nat.add_le_add_right (Nat.add_le_add_right hOffsetHigh _) _).trans hOneBin
      exact core45_nonseed_binary_lt_of_weighted_ranks_of_depth
        (d := d) (M := M) (L := L) (k := k) (j := j) (smallSeedBound := M)
        (smallWeight := small) (fullWeight := full) (restWeight := rest) (cut := cut)
        h hS hm4 he4 hb hCore hGDepth rfl hBlockCount hProd hKProd hWS
        hScale hQ hTwoPow hCutLo hF hR hZeroHigh hOneHigh hBlockUse
    · have heLow : e < e0 := lt_of_not_ge he
      by_cases hjSmall : j ≤ 3
      · have hmSmall : m ≤ 202258 :=
          core45_binary_le_of_at_most_three_nonseeds_and_low_eleven h hS hm4 he4 hb hCore
            hCount (show g ≤ 10 by omega) hNLo hjSmall (hWS.trans hSmallHi) (heLow.trans_le hE0Hi)
        exact hmSmall.trans_lt hCutHi
      change e % 4 = 2 at he4
      change e0 % 4 = 2 at hE0Mod
      have heCap : e ≤ e0 - 4 := by omega
      have hY : (1 + (11 : ℕ) ^ e) / 122 < 2 ^ (ell + 1) :=
        (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heCap) 1)).trans_lt hYPow
      have hZeroLow : lowOffset + full < cut :=
        (Nat.add_le_add_right hOffsetLow _).trans_lt hZero
      have hOneBinLow : lowOffset + rest + (cut / 4 + 5) < cut := calc
        _ < offset + rest + (cut / 4 + 6) := by omega
        _ ≤ cut := hOneBin
      have hOneElevenLow : lowOffset + rest + ell < cut :=
        (Nat.add_le_add_right (Nat.add_le_add_right hOffsetLow _) _).trans_lt hOneEleven
      have hTwoBinLow : lowOffset + two + (cut / 2 + 9) < cut :=
        (Nat.add_le_add_right (Nat.add_le_add_right hOffsetLow _) _).trans_lt hTwoBin
      have hTwoElevenLow : lowOffset + two + (cut / 4 + 5 + ell) < cut :=
        (Nat.add_le_add_right (Nat.add_le_add_right hOffsetLow _) _).trans_lt hTwoEleven
      exact core45_many_nonseed_binary_lt_of_weighted_ranks_of_depth
        (d := d) (M := M) (L := L) (j := j) (k := k) (smallSeedBound := M)
        (smallWeight := small) (ell := ell) (cut := cut)
        (weightTwo := two) (weightThree := rest) (weightFour := full)
        h hS hm4 he4 hb hCore hDepth hGDepth rfl hBlockCount hProd hKProd hWS
        hScale hTwoPow hCutLo hY hT hR hF hZeroLow hOneBinLow hOneElevenLow hTwoBinLow hTwoElevenLow hBlockUse
  change cut % 4 = 2 at hCutMod
  change m % 4 = 2 at hm4
  change m ≤ cut - 4
  omega

/-- For nine or ten large exteriors, the binary exponent bounds hold
throughout the eleven exponent range. -/
theorem core45_nine_ten_large_binary_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → 9 ≤ G.card → m ≤ (if G.card = 9 then 213670 else 394346) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ (if G.card = 9 then 204882 else 376626)) := by
  intro P T G m hCount hG
  obtain ⟨_, _, _, hNear, hFar⟩ :=
    core45_nine_or_ten_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  have hCapNear : m ≤ nineTenLargeBinaryCut true G.card - 4 :=
    binary_cap_of_small_product true h hS hm4 he4 hb hCore hCount hG hNear
  have hCapFar (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) :
      m ≤ nineTenLargeBinaryCut false G.card - 4 :=
    binary_cap_of_small_product false h hS hm4 he4 hb hCore hCount hG (hFar hAbsent)
  refine ⟨?_, fun hAbsent => ?_⟩
  · by_cases hNine : G.card = 9 <;> simpa [nineTenLargeBinaryCut, hNine] using hCapNear
  · by_cases hNine : G.card = 9 <;> simpa [nineTenLargeBinaryCut, hNine] using hCapFar hAbsent

#print axioms binary_cap_of_small_product
#print axioms core45_nine_ten_large_binary_le_at_twenty

end OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven
