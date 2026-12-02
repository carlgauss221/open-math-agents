import Erdos1052Z11EightLargeProfilesAtTwenty
import Erdos1052Z11EightLargeBinaryExponentConstants
import Erdos1052Z11NearBinaryBoundOfMixedPrefix
import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightLargeBinaryCapsAtTwenty

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11EightLargeBinaryExponentConstants
  (eightLargeBinaryCap eightLargeBinaryCut eightLargeBinarySmallWeight eightLargeBinaryTailWeight
    eight_large_binary_cut_parameters)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FarEighteenDenominatorModel (core45_denominator_model_of_small_product)
open OMA.Erdos1052Z11MixedDenominatorGap (exists_mixed_denominator_prefix_of_scale_of_card)
open OMA.Erdos1052Z11NearBinaryBoundOfMixedPrefix (core45_binary_lt_of_mixed_denominator_prefix)
open private W from Erdos1052Z11Without240283
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

private theorem binary_cap_of_small_product {n b : ℕ} (close : Bool)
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
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    G.card = 8 → S.card = 12 → 1 ≤ N.card → N.card ≤ 5 →
    (∏ p ∈ S, p) ≤ 10 ^ (if close then 361 else 355) →
    m ≤ eightLargeBinaryCap close N.card := by
  intro P T S G m e N hG hSize hNLo hNHi hProd
  let M : ℕ := 10 ^ (if close then 361 else 355)
  let L : ℕ := 2047 * 10 ^ (if close then 555 else 549)
  let smallWeight := eightLargeBinarySmallWeight close
  let K := eightLargeBinaryTailWeight close
  let offset := 386 + smallWeight
  let cut := eightLargeBinaryCut close N.card
  let Q := ∏ p ∈ coreWith2179742219647188991 b ∪ S, W p
  let D := insert (2 ^ m) (insert (11 ^ e) G)
  obtain ⟨hScale, hSmallPow, hLargePow, hMass, hHeavy, hKCut, hCutLo, hBlockPow, hCutMod⟩ :=
    eight_large_binary_cut_parameters close hNLo hNHi
  change (∏ p ∈ S, p) ≤ M at hProd
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hWS : (∑ p ∈ S, padicValNat 2 (p + 1)) ≤ smallWeight :=
    small_successor_sum_le (size := 12) hSize.le hSPos hProd hSmallPow
  have hTotal := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, padicValNat 2 (p + 1)) + (G.card - N.card) +
    (∑ p ∈ N, padicValNat 2 (p + 1)) + 379 at hTotal
  have hBudget : m ≤ offset + ∑ p ∈ N, padicValNat 2 (p + 1) := by
    dsimp only [offset]
    omega
  obtain ⟨hDSize, hDPos, hQPos, hQDen, hQBalance⟩ :=
    core45_denominator_model_of_small_product h hS hm4 he4 hb hCore hProd
  change D.card = G.card + 2 at hDSize
  change Q.den ≤ 10 ^ 194 * M at hQDen
  have hTen : D.card = 10 := by omega
  have hQScale : 2046 * Q.den < L := (Nat.mul_le_mul_left 2046 hQDen).trans_lt hScale
  have hQScaleOld : 1022 * Q.den < L :=
    (Nat.mul_le_mul_right Q.den (by decide : 1022 ≤ 2046)).trans_lt hQScale
  obtain ⟨U, hUD, hUCard, hUSmall, hUProd⟩ :=
    exists_mixed_denominator_prefix_of_scale_of_card (d := 10) (k := 5) hTen.le
      (show 5 ≤ D.card by omega) hDPos hQPos hQScale hQBalance
  have hCut : m < cut :=
    core45_binary_lt_of_mixed_denominator_prefix
      (d := 5) (count := N.card) (scale := L) (K := K) (offset := offset)
      h hS hm4 he4 hb hCore le_rfl (Finset.card_pos.mp hNLo) hBudget hProd
      ⟨hTen, hDPos, hQPos, hQScaleOld, hQBalance⟩
      ⟨U, hUD, hUCard, hUSmall, hUProd⟩ hLargePow hMass hHeavy hKCut hCutLo hBlockPow
  change cut % 4 = 2 at hCutMod
  change m % 4 = 2 at hm4
  change m ≤ cut - 4
  omega

/-- The number of large primes outside both seeds bounds the binary exponent
for eight large exteriors at twenty, uniformly in the eleven exponent. -/
theorem core45_eight_large_binary_caps_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → 1 ≤ N.card ∧ N.card ≤ 5 ∧
      m ≤ eightLargeBinaryCap true N.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ eightLargeBinaryCap false N.card) := by
  intro P T G m e N hCount hG
  obtain ⟨_, hSize, _, _, _, _, hNLo, hNHi, hNear, hFar⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  exact ⟨hNLo, hNHi,
    binary_cap_of_small_product true h hS hm4 he4 hb hCore hG hSize hNLo hNHi hNear,
    fun hAbsent =>
      binary_cap_of_small_product false h hS hm4 he4 hb hCore hG hSize hNLo hNHi (hFar hAbsent)⟩

#print axioms core45_eight_large_binary_caps_at_twenty

end OMA.Erdos1052Z11EightLargeBinaryCapsAtTwenty
