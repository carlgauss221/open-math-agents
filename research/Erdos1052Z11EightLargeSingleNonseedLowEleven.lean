import Erdos1052Z11EightLargeHighElevenBinaryCaps
import Erdos1052Z11SevenLargeSingleNonseedLowEleven
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightLargeSingleNonseedLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11SevenLargeSingleNonseedLowEleven (core45_single_nonseed_eleven_supplier_at_twenty)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryCaps (core45_eight_large_high_eleven_binary_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants (eightLargeHighElevenBinaryCap)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds
open private binary_lt_of_eleven_power_bound from Erdos1052Z11SevenLargeSingleNonseedLowEleven

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

/-- The eleven supplier of the single large nonseed couples the seed powers. -/
theorem core45_eight_large_single_nonseed_eleven_power_bounds_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card = 1 →
      122 * 2 ^ (m - 1597) ≤ 1 + 11 ^ e ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → 122 * 2 ^ (m - 1577) ≤ 1 + 11 ^ e) := by
  intro P T G m e N hCount hG hN
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let w (p : ℕ) := padicValNat 2 (p + 1)
  obtain ⟨_, hSize, _, _, _, _, _, _, hProd, hFarProd⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change S.card = 12 at hSize
  obtain ⟨r, _, _, _, _, _, _, hSplit, hSeed⟩ :=
    core45_single_nonseed_eleven_supplier_at_twenty h hS hm4 he4 hb hCore hCount hN
  change m = 379 + (G.card - 1) + (∑ p ∈ S, w p) + w r at hSplit
  rw [hG] at hSplit
  change 122 * (2 : ℕ) ^ w r ≤ 1 + 11 ^ e at hSeed
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  have hCouple (k : ℕ) (hCap : (∑ p ∈ S, w p) ≤ k) :
      122 * (2 : ℕ) ^ (m - (386 + k)) ≤ 1 + 11 ^ e := by
    have hWr : m - (386 + k) ≤ w r := by omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hWr)).trans hSeed
  exact ⟨hCouple 1211 (small_successor_sum_le (size := 12) hSize.le hSPos hProd (by decide +kernel)),
    fun hAbsent => hCouple 1191
      (small_successor_sum_le (size := 12) hSize.le hSPos (hFarProd hAbsent) (by decide +kernel))⟩

/-- Below the high-eleven threshold, the eleven supplier bounds the binary exponent. -/
theorem core45_eight_large_single_nonseed_binary_caps_at_low_eleven {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card = 1 →
      (e < 8578 → m ≤ 31250) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 8486 → m ≤ 30910) := by
  intro P T G m e N hCount hG hN
  obtain ⟨hPower, hFar⟩ := core45_eight_large_single_nonseed_eleven_power_bounds_at_twenty
    h hS hm4 he4 hb hCore hCount hG hN
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  refine ⟨fun he => ?_, fun hAbsent he => ?_⟩
  · have hLt : m < 31254 := binary_lt_of_eleven_power_bound (eCap := 8574)
      (by omega : e ≤ 8574) hPower (by decide +kernel)
    omega
  · have hLt : m < 30914 := binary_lt_of_eleven_power_bound (eCap := 8482)
      (by omega : e ≤ 8482) (hFar hAbsent) (by decide +kernel)
    omega

/-- With a single large nonseed, the bounds by binary factor count hold
throughout the eleven exponent range. -/
theorem core45_eight_large_single_nonseed_binary_caps_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card = 1 → 2 ≤ B.card ∧ B.card ≤ 5 ∧
      m ≤ eightLargeHighElevenBinaryCap true 1 B.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ eightLargeHighElevenBinaryCap false 1 B.card) := by
  intro P T G m e B N hCount hG hN
  obtain ⟨_, _, hBLo, hBHi, hNear, hFar⟩ :=
    core45_eight_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG
  change 2 ≤ B.card at hBLo
  change B.card ≤ 5 at hBHi
  change (8578 ≤ e → m ≤ eightLargeHighElevenBinaryCap true N.card B.card) at hNear
  change ((∀ c ∈ closePrimes, ¬ c ∣ n) → 8486 ≤ e →
    m ≤ eightLargeHighElevenBinaryCap false N.card B.card) at hFar
  rw [hN] at hNear hFar
  obtain ⟨hLow, hLowFar⟩ := core45_eight_large_single_nonseed_binary_caps_at_low_eleven
    h hS hm4 he4 hb hCore hCount hG hN
  have hMin (close : Bool) : 31250 ≤ eightLargeHighElevenBinaryCap close 1 B.card := by
    have hCases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rcases hCases with hB | hB | hB | hB <;> rw [hB] <;> cases close <;> decide
  refine ⟨hBLo, hBHi, ?_, ?_⟩
  · by_cases he : 8578 ≤ e
    · exact hNear he
    · exact (hLow (lt_of_not_ge he)).trans (hMin true)
  · intro hAbsent
    by_cases he : 8486 ≤ e
    · exact hFar hAbsent he
    · exact (hLowFar hAbsent (lt_of_not_ge he)).trans
        ((by decide : 30910 ≤ 31250).trans (hMin false))

#print axioms core45_eight_large_single_nonseed_eleven_power_bounds_at_twenty
#print axioms core45_eight_large_single_nonseed_binary_caps_at_low_eleven
#print axioms core45_eight_large_single_nonseed_binary_caps_at_twenty

end OMA.Erdos1052Z11EightLargeSingleNonseedLowEleven
