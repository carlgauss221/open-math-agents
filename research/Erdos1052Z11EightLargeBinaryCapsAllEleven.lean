import Erdos1052Z11EightLargeTwoNonseedsLowEleven
import Erdos1052Z11SevenLargeThreeNonseedsLowEleven
import Erdos1052Z11SevenLargeFourNonseedWeightRank
import Erdos1052Z11EightLargeManyNonseedsLowElevenConstants
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightLargeBinaryCapsAllEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11SevenLargeThreeNonseedsLowEleven (core45_three_nonseed_weight_le_of_eleven_seed_bound)
open OMA.Erdos1052Z11SevenLargeFourNonseedWeightRank
  (core45_many_nonseed_binary_lt_of_weighted_ranks_of_depth)
open OMA.Erdos1052Z11EightLargeBinaryExponentConstants (eightLargeBinarySmallWeight)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants (eightLargeHighElevenLower eightLargeRankWeight)
open OMA.Erdos1052Z11EightLargeManyNonseedsLowElevenConstants
  (eightLargeElevenTailLog eightLargeManyNonseedsLowElevenBinaryCut
    eight_large_low_eleven_many_nonseed_parameters)
open OMA.Erdos1052Z11EightLargeSingleNonseedLowEleven
  (core45_eight_large_single_nonseed_binary_caps_at_low_eleven)
open OMA.Erdos1052Z11EightLargeTwoNonseedsLowEleven
  (core45_eight_large_two_nonseeds_binary_caps_at_low_eleven)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryCaps
  (core45_eight_large_binary_le_of_high_eleven_at_twenty)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 40000

/-- Three large nonseeds reduce the binary exponent in the low eleven windows. -/
theorem core45_eight_large_three_nonseeds_binary_caps_at_low_eleven {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card = 3 →
      (e < 8578 → m ≤ 62514) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 8486 → m ≤ 61838) := by
  intro P T G m e N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let Y := (1 + 11 ^ e) / 122
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hSplit := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = W + (G.card - N.card) + (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hSplit
  rw [hG, hN] at hSplit
  have hNumerical {cap ell : ℕ} (he : e ≤ cap)
      (hLimit : (1 + (11 : ℕ) ^ cap) / 122 < 2 ^ (ell + 1)) :
      m ≤ 384 + W + (m / 2 + 9 + ell) ∨ m ≤ 384 + W + (m / 2 + m / 4 + 14) := by
    have hY : Y < 2 ^ (ell + 1) :=
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) he) 1)).trans_lt hLimit
    have hWeight := core45_three_nonseed_weight_le_of_eleven_seed_bound h hS hm4 he4 hb hCore hN hY
    change (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ max (m / 2 + 9 + ell) (m / 2 + m / 4 + 14) at hWeight
    rcases le_total (m / 2 + 9 + ell) (m / 2 + m / 4 + 14) with hLe | hLe
    · rw [max_eq_right hLe] at hWeight
      exact Or.inr (by omega)
    · rw [max_eq_left hLe] at hWeight
      exact Or.inl (by omega)
  obtain ⟨_, hSize, _, _, _, _, _, _, hProd, hFarProd⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change S.card = 12 at hSize
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  refine ⟨?_, ?_⟩
  · intro he
    have hWeight : W ≤ 1211 :=
      small_successor_sum_le (size := 12) hSize.le hSPos hProd (by decide +kernel)
    have hCap := hNumerical (cap := 8574) (ell := 29654) (by omega) (by decide +kernel)
    omega
  · intro hAbsent he
    have hWeight : W ≤ 1191 :=
      small_successor_sum_le (size := 12) hSize.le hSPos (hFarProd hAbsent) (by decide +kernel)
    have hCap := hNumerical (cap := 8482) (ell := 29335) (by omega) (by decide +kernel)
    omega


/-- With four or five large nonseeds and a small eleven seed, four of
the five smallest denominators are exterior primes. The successor-weight
bounds force at least three large nonseeds outside that prefix. -/
private theorem many_nonseed_binary_cap_of_small_product (close : Bool) {n b : ℕ}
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
    let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    G.card = 8 → S.card = 12 → (N.card = 4 ∨ N.card = 5) → B.card ≤ 6 - N.card + 1 →
    (∏ p ∈ S, p) ≤ 10 ^ (if close then 361 else 355) →
    e < eightLargeHighElevenLower close →
    m ≤ eightLargeManyNonseedsLowElevenBinaryCut close N.card - 4 := by
  intro P T S G m e B N hG hSize hJ hB hProd he
  let j := N.card
  let k := 6 - j
  let M : ℕ := 10 ^ (if close then 361 else 355)
  let L : ℕ := 2047 * 10 ^ (if close then 555 else 549)
  let smallWeight := eightLargeBinarySmallWeight close
  let ell := eightLargeElevenTailLog close
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let cut := eightLargeManyNonseedsLowElevenBinaryCut close j
  obtain ⟨hScale, hSmallPow, hYPow, hBinary, hCutLo, hWeightTwo, hWeightThree, hWeightFour,
    hZero, hOneBin, hOneEleven, hTwoBin, hTwoEleven, hBlock, hCutMod, _⟩ :=
    eight_large_low_eleven_many_nonseed_parameters close hJ
  change (∏ p ∈ S, p) ≤ M at hProd
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hWS : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight :=
    small_successor_sum_le (size := 12) hSize.le hSPos hProd hSmallPow
  have hKProd : (∏ p ∈ K, p) ≤ M :=
    (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => hSPos p hp)).trans hProd
  change e % 4 = 2 at he4
  have heCap : e ≤ eightLargeHighElevenLower close - 4 := by
    cases close <;> simp [eightLargeHighElevenLower] at he ⊢ <;> omega
  have hY : (1 + (11 : ℕ) ^ e) / 122 < 2 ^ (ell + 1) :=
    (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heCap) 1)).trans_lt hYPow
  have hOffset : 379 + (G.card - j) + smallWeight = 387 - j + smallWeight := by
    change j = 4 ∨ j = 5 at hJ
    omega
  have hmCut : m < cut :=
    core45_many_nonseed_binary_lt_of_weighted_ranks_of_depth
      (d := 5) (M := M) (L := L) (j := j) (k := k) (smallSeedBound := M)
      (smallWeight := smallWeight) (ell := ell) (cut := cut)
      (weightTwo := eightLargeRankWeight close (j - 2))
      (weightThree := eightLargeRankWeight close (j - 1))
      (weightFour := eightLargeRankWeight close j)
      h hS hm4 he4 hb hCore (by decide) hG rfl hB hProd hKProd hWS
      hScale hBinary hCutLo hY hWeightTwo hWeightThree hWeightFour
      (hOffset.symm ▸ hZero) (hOffset.symm ▸ hOneBin) (hOffset.symm ▸ hOneEleven)
      (hOffset.symm ▸ hTwoBin) (hOffset.symm ▸ hTwoEleven) hBlock
  change cut % 4 = 2 at hCutMod
  change m % 4 = 2 at hm4
  change m ≤ cut - 4
  omega

/-- Ranked exterior prefixes bound the binary exponent for the two larger
nonseed counts in the low eleven windows. -/
theorem core45_eight_large_many_nonseeds_binary_caps_at_low_eleven {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → (N.card = 4 ∨ N.card = 5) →
      (e < 8578 → m ≤ eightLargeManyNonseedsLowElevenBinaryCut true N.card - 4) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 8486 →
        m ≤ eightLargeManyNonseedsLowElevenBinaryCut false N.card - 4) := by
  intro P T G m e N hCount hG hJ
  let B := G.filter (fun p => p ∣ (2 ^ m + 1) / 5)
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, hSize, hPart, _, hELo, _, _, _, hProd, hFarProd⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 8 at hPart
  change 1 ≤ E.card at hELo
  have hB : B.card ≤ 6 - N.card + 1 := by omega
  exact ⟨fun he => many_nonseed_binary_cap_of_small_product true
      h hS hm4 he4 hb hCore hG hSize hJ hB hProd he,
    fun hAbsent he => many_nonseed_binary_cap_of_small_product false
      h hS hm4 he4 hb hCore hG hSize hJ hB (hFarProd hAbsent) he⟩

/-- Eight exterior primes above 10^45 with at most twenty exteriors give a
uniform bound on the binary exponent for both 45-prime cores. -/
theorem core45_eight_large_binary_le_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    T.card ≤ 20 → G.card = 8 → m ≤ 113682 ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ 112446) := by
  intro P T G m hCount hG
  let e := n.factorization 11
  let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
  obtain ⟨hHigh, hHighFar⟩ :=
    core45_eight_large_binary_le_of_high_eleven_at_twenty h hS hm4 he4 hb hCore hCount hG
  obtain ⟨_, _, _, _, _, _, hNLo, hNHi, _, _⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change 1 ≤ N.card at hNLo
  change N.card ≤ 5 at hNHi
  have hLow : (e < 8578 → m ≤ 110910) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 8486 → m ≤ 109714) := by
    by_cases hN1 : N.card = 1
    · obtain ⟨hNear, hFar⟩ := core45_eight_large_single_nonseed_binary_caps_at_low_eleven
        h hS hm4 he4 hb hCore hCount hG hN1
      exact ⟨fun he => (hNear he).trans (by decide), fun hAbsent he => (hFar hAbsent he).trans (by decide)⟩
    by_cases hN2 : N.card = 2
    · obtain ⟨hNear, hFar⟩ := core45_eight_large_two_nonseeds_binary_caps_at_low_eleven
        h hS hm4 he4 hb hCore hCount hG hN2
      exact ⟨fun he => (hNear he).trans (by decide), fun hAbsent he => (hFar hAbsent he).trans (by decide)⟩
    by_cases hN3 : N.card = 3
    · obtain ⟨hNear, hFar⟩ := core45_eight_large_three_nonseeds_binary_caps_at_low_eleven
        h hS hm4 he4 hb hCore hCount hG hN3
      exact ⟨fun he => (hNear he).trans (by decide), fun hAbsent he => (hFar hAbsent he).trans (by decide)⟩
    have hJ : N.card = 4 ∨ N.card = 5 := by omega
    obtain ⟨hNear, hFar⟩ := core45_eight_large_many_nonseeds_binary_caps_at_low_eleven
      h hS hm4 he4 hb hCore hCount hG hJ
    have hMax (close : Bool) :
        eightLargeManyNonseedsLowElevenBinaryCut close N.card - 4 ≤ if close then 110910 else 109714 := by
      rcases hJ with hc | hc <;> rw [hc] <;> cases close <;> decide
    exact ⟨fun he => (hNear he).trans (hMax true), fun hAbsent he => (hFar hAbsent he).trans (hMax false)⟩
  refine ⟨?_, ?_⟩
  · by_cases he : 8578 ≤ e
    · exact hHigh he
    · exact (hLow.1 (lt_of_not_ge he)).trans (by decide)
  · intro hAbsent
    by_cases he : 8486 ≤ e
    · exact hHighFar hAbsent he
    · exact (hLow.2 hAbsent (lt_of_not_ge he)).trans (by decide)

#print axioms core45_eight_large_three_nonseeds_binary_caps_at_low_eleven
#print axioms core45_eight_large_many_nonseeds_binary_caps_at_low_eleven
#print axioms core45_eight_large_binary_le_at_twenty

end OMA.Erdos1052Z11EightLargeBinaryCapsAllEleven
