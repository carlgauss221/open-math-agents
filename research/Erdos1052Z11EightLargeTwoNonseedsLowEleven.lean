import Erdos1052Z11EightLargeSingleNonseedLowEleven
import Erdos1052Z11SevenLargeTwoNonseedsLowEleven
import Erdos1052Z11AtTwentyMixedExponentBounds
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightLargeTwoNonseedsLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11EightLargeProfilesAtTwenty (core45_eight_large_profiles_at_twenty)
open OMA.Erdos1052Z11SevenLargeTwoNonseedsLowEleven (core45_two_nonseeds_terminal_supplier_with_pair_at_twenty)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryCaps (core45_eight_large_high_eleven_binary_caps_at_twenty)
open OMA.Erdos1052Z11EightLargeHighElevenBinaryConstants (eightLargeHighElevenBinaryCap)
open OMA.Erdos1052Z11EightLargeSingleNonseedLowEleven (core45_eight_large_single_nonseed_binary_caps_at_twenty)
open private small_successor_sum_le from Erdos1052Z11AtTwentyMixedExponentBounds
open private two_nonseed_weight_le_of_eleven_terminal from Erdos1052Z11SevenLargeTwoNonseedsLowEleven

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 40000

/-- With two large nonseeds, the type of the two successor suppliers
improves the binary exponent bounds in the low eleven windows. -/
theorem core45_eight_large_two_nonseeds_binary_caps_at_low_eleven {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card = 2 →
      (e < 8578 → m ≤ 41670) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 8486 → m ≤ 41218) := by
  intro P T G m e N hCount hG hTwo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hSplit, hCases⟩ :=
    core45_two_nonseeds_terminal_supplier_with_pair_at_twenty h hS hm4 he4 hb hCore hTwo
  change m = 379 + (G.card - 2) + W + ∑ p ∈ N, padicValNat 2 (p + 1) at hSplit
  change m ≤ 4 * (379 + (G.card - 2) + W) + 18 ∨
    (∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧ ∀ p ∈ N, p ≤ r) at hCases
  rw [hG] at hSplit hCases
  have hNumerical {cap logCap : ℕ} (heHi : e ≤ cap)
      (hCut : (1 + (11 : ℕ) ^ cap) / 122 < 2 ^ (logCap + 1)) :
      m ≤ 4 * (385 + W) + 18 ∨ m ≤ 385 + W + logCap + (m / 4 + 5) ∨ m ≤ 385 + W + logCap + 3 := by
    rcases hCases with hBinary | ⟨r, hrN, q, hqE, hAfter, hLink, _⟩
    · exact Or.inl hBinary
    have hYCap : Y < 2 ^ (logCap + 1) :=
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heHi) 1)).trans_lt hCut
    have hWeights := two_nonseed_weight_le_of_eleven_terminal (F := N) h hS hm4 he4 hb hCore
      (fun _ hp => hp) hTwo (fun _ _ _ hz _ => hz) hrN hqE hAfter hLink hYCap
    change (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ logCap + (m / 4 + 5) ∨
      (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ logCap + 3 at hWeights
    omega
  obtain ⟨_, hSize, _, _, _, _, _, _, hProd, hFarProd⟩ :=
    core45_eight_large_profiles_at_twenty h hS hm4 he4 hb hCore hCount hG
  change S.card = 12 at hSize
  have hSPos (p : ℕ) (hp : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_filter _ hp)).1))).pos
  refine ⟨?_, ?_⟩
  · intro heLoWindow
    have hWeight : W ≤ 1211 :=
      small_successor_sum_le (size := 12) hSize.le hSPos hProd (by decide +kernel)
    have hmHi := hNumerical (logCap := 29654) (cap := 8574) (by omega) (by decide +kernel)
    omega
  · intro hAbsent heLoWindow
    have hWeight : W ≤ 1191 :=
      small_successor_sum_le (size := 12) hSize.le hSPos (hFarProd hAbsent) (by decide +kernel)
    have hmHi := hNumerical (logCap := 29335) (cap := 8482) (by omega) (by decide +kernel)
    omega

/-- At most two large nonseeds give the bounds by binary factor count
throughout the eleven exponent range. -/
theorem core45_eight_large_at_most_two_nonseeds_binary_caps_at_twenty {n b : ℕ}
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
    T.card ≤ 20 → G.card = 8 → N.card ≤ 2 → 2 ≤ B.card ∧ B.card ≤ 5 ∧
      m ≤ eightLargeHighElevenBinaryCap true N.card B.card ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → m ≤ eightLargeHighElevenBinaryCap false N.card B.card) := by
  intro P T G m e B N hCount hG hN
  obtain ⟨hNLo, _, hBLo, hBHi, hNear, hFar⟩ :=
    core45_eight_large_high_eleven_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG
  change 1 ≤ N.card at hNLo
  change 2 ≤ B.card at hBLo
  change B.card ≤ 5 at hBHi
  by_cases hN1 : N.card = 1
  · rw [hN1]
    exact core45_eight_large_single_nonseed_binary_caps_at_twenty h hS hm4 he4 hb hCore hCount hG hN1
  have hN2 : N.card = 2 := by omega
  change (8578 ≤ e → m ≤ eightLargeHighElevenBinaryCap true N.card B.card) at hNear
  change ((∀ c ∈ closePrimes, ¬ c ∣ n) → 8486 ≤ e →
    m ≤ eightLargeHighElevenBinaryCap false N.card B.card) at hFar
  obtain ⟨hLow, hLowFar⟩ := core45_eight_large_two_nonseeds_binary_caps_at_low_eleven
    h hS hm4 he4 hb hCore hCount hG hN2
  have hMin (close : Bool) : 41670 ≤ eightLargeHighElevenBinaryCap close N.card B.card := by
    have hCases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rw [hN2]
    rcases hCases with hB | hB | hB | hB <;> rw [hB] <;> cases close <;> decide
  refine ⟨hBLo, hBHi, ?_, ?_⟩
  · by_cases he : 8578 ≤ e
    · exact hNear he
    · exact (hLow (lt_of_not_ge he)).trans (hMin true)
  · intro hAbsent
    by_cases he : 8486 ≤ e
    · exact hFar hAbsent he
    · exact (hLowFar hAbsent (lt_of_not_ge he)).trans
        ((by decide : 41218 ≤ 41670).trans (hMin false))

#print axioms core45_eight_large_two_nonseeds_binary_caps_at_low_eleven
#print axioms core45_eight_large_at_most_two_nonseeds_binary_caps_at_twenty

end OMA.Erdos1052Z11EightLargeTwoNonseedsLowEleven
