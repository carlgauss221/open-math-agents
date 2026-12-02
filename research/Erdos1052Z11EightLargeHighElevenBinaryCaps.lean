import Erdos1052Z11EightLargeProfilesAtTwenty
import Erdos1052Z11EightLargeSingleNonseed
import Erdos1052Z11EightLargeHighElevenBinaryConstants
import Erdos1052Z11SevenLargeNonseedWeightRank
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightLargeHighElevenBinaryCaps

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeSingleNonseed (core45_eight_large_single_nonseed_needs_two_eleven_factors)
open OMA.Erdos1052Z11EightLargeBinaryExponentConstants (eightLargeBinarySmallWeight)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants
  (eightLargeHighElevenLower eightLargeHighElevenBinaryCut eightLargeHighElevenBinaryCap
    eight_large_high_eleven_binary_parameters eight_large_high_eleven_binary_cap_le)
open OMA.Erdos1052Z11SevenLargeNonseedWeightRank (core45_nonseed_binary_lt_of_weighted_ranks_of_depth)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

private theorem high_binary_cap_of_small_product {n b : ℕ} (close : Bool)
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
    G.card = 8 → S.card = 12 → 1 ≤ N.card → N.card ≤ 5 → 2 ≤ B.card → B.card ≤ 5 →
    (∏ p ∈ S, p) ≤ 10 ^ (if close then 361 else 355) →
    eightLargeHighElevenLower close ≤ e → m ≤ eightLargeHighElevenBinaryCap close N.card B.card := by
  intro P T S G m e B N hG hSize hNLo hNHi hBLo hBHi hProd he
  let M : ℕ := 10 ^ (if close then 361 else 355)
  let L : ℕ := 2047 * 10 ^ (if close then 555 else 549)
  let smallWeight := eightLargeBinarySmallWeight close
  let K := S.filter (fun p => p ∣ 2 ^ m + 1 ∨ p ∣ 1 + 11 ^ e)
  let k := B.card - 1
  let cut := eightLargeHighElevenBinaryCut close N.card B.card
  obtain ⟨hScale, hSmallPow, hQPow, hTwo, hCutLo, hFullPow, hRestPow, hMass, hHeavy,
    hBlock, hCutMod⟩ :=
    eight_large_high_eleven_binary_parameters close hNLo hNHi hBLo hBHi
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
  have hQ : L ^ 16 ≤ (11 : ℕ) ^ e :=
    hQPow.trans (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he)
  have hBCount : B.card ≤ k + 1 := by dsimp only [k]; omega
  have hCut : m < cut :=
    core45_nonseed_binary_lt_of_weighted_ranks_of_depth
      (d := 5) (M := M) (L := L) (k := k) (j := N.card) (smallSeedBound := M)
      h hS hm4 he4 hb hCore hG rfl hBCount hProd hKProd hWS hScale hQ hTwo hCutLo
      hFullPow hRestPow hMass hHeavy hBlock
  change cut % 4 = 2 at hCutMod
  change m % 4 = 2 at hm4
  change m ≤ cut - 4
  omega

/-- Five bounded exterior ranks sharpen the binary exponent caps when both
seed powers lie above the prefix. -/
theorem core45_eight_large_high_eleven_binary_caps_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → 1 ≤ N.card ∧ N.card ≤ 5 ∧ 2 ≤ B.card ∧ B.card ≤ 5 ∧
      (eightLargeHighElevenLower true ≤ e → m ≤ eightLargeHighElevenBinaryCap true N.card B.card) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → eightLargeHighElevenLower false ≤ e →
        m ≤ eightLargeHighElevenBinaryCap false N.card B.card) := by
  intro P T G m e B N hCount hG
  let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
  obtain ⟨_, hSize, hPart, hBLo, hELo, _, hNLo, hNHi, hNear, hFar⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change B.card + E.card + N.card = 8 at hPart
  change 1 ≤ E.card at hELo
  change 1 ≤ N.card at hNLo
  have hBHi : B.card ≤ 5 := by
    by_cases hN : N.card = 1
    · have hEHi := core45_eight_large_single_nonseed_needs_two_eleven_factors
        h hS hm4 he4 hb hCore hCount hG hN
      change 2 ≤ E.card at hEHi
      omega
    · omega
  exact ⟨hNLo, hNHi, hBLo, hBHi,
    fun he => high_binary_cap_of_small_product true
      h hS hm4 he4 hb hCore hG hSize hNLo hNHi hBLo hBHi hNear he,
    fun hAbsent he => high_binary_cap_of_small_product false
      h hS hm4 he4 hb hCore hG hSize hNLo hNHi hBLo hBHi (hFar hAbsent) he⟩

/-- The high-eleven cap is uniform in both seed factor counts. -/
theorem core45_eight_large_binary_le_of_high_eleven_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    T.card ≤ 20 → G.card = 8 → (8578 ≤ e → m ≤ 113682) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → 8486 ≤ e → m ≤ 112446) := by
  intro P T G m e hCount hG
  obtain ⟨hNLo, hNHi, hBLo, hBHi, hNear, hFar⟩ :=
    core45_eight_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG
  exact ⟨fun he => (hNear he).trans (eight_large_high_eleven_binary_cap_le true hNLo hNHi hBLo hBHi),
    fun hAbsent he => (hFar hAbsent he).trans
      (eight_large_high_eleven_binary_cap_le false hNLo hNHi hBLo hBHi)⟩

#print axioms core45_eight_large_high_eleven_binary_caps_at_twenty
#print axioms core45_eight_large_binary_le_of_high_eleven_at_twenty

end OMA.Erdos1052Z11EightLargeHighElevenBinaryCaps
