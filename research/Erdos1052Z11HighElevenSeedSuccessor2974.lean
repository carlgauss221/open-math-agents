import Erdos1052Z11DividedLatticeData2974
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11HighElevenSeedSuccessor2974

open OMA.Erdos1052Z11DividedLatticeData2974

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 9000

/-- The eleven valuation of the terminal successor is that of its odd part. -/
theorem terminal_eleven_weight_eq_at_2974 {r w q : ℕ}
    (hrSucc : r + 1 = 2 ^ w * q) (hq : 0 < q) :
    padicValNat 11 (r + 1) = padicValNat 11 q := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hCoprime : Nat.Coprime 11 (2 ^ w) := (by decide : Nat.Coprime 11 2).pow_right w
  have hNotDvd : ¬ (11 : ℕ) ∣ 2 ^ w := by
    intro hDvd
    have hOne : (11 : ℕ) ∣ 1 := hCoprime.dvd_of_dvd_mul_right
      (by simpa only [one_mul] using hDvd)
    exact (by decide : ¬ (11 : ℕ) ∣ 1) hOne
  have hZero : padicValNat 11 (2 ^ w) = 0 := padicValNat.eq_zero_of_not_dvd hNotDvd
  rw [hrSucc, padicValNat.mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hq.ne',
    hZero, zero_add]

/-- The seed congruence bounds the smaller eleven weight. The total budget then
forces one of the two large successors to have the stated eleven divisor. -/
theorem large_eleven_seed_successor_high2974 {k j smallWeight terminalWeight y z s : ℕ}
    (hj : j ≤ 4) (hsPos : 0 < s) (hs : s ≤ smallElevenSeedProductCap2974 j)
    (hY : dividedElevenSeed2974 = y * z * s)
    (hTotal : 2974 ≤ binaryElevenCapForCount2974 (k - j) + smallWeight + terminalWeight +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1)) :
    (11 : ℕ) ^ largeElevenWeightFloor2974 k j smallWeight terminalWeight ∣ y + 1 ∨
      (11 : ℕ) ^ largeElevenWeightFloor2974 k j smallWeight terminalWeight ∣ z + 1 := by
  let D := (11 : ℕ) ^ (minimumLargeElevenWeightCap2974 j + 1)
  have hExp : minimumLargeElevenWeightCap2974 j + 1 ≤ 2974 := by
    interval_cases j <;> decide
  have hCut : 122 * smallElevenSeedProductCap2974 j - 1 < D := by
    dsimp [D]
    interval_cases j <;> decide +kernel
  have hOneSmall : padicValNat 11 (y + 1) ≤ minimumLargeElevenWeightCap2974 j ∨
      padicValNat 11 (z + 1) ≤ minimumLargeElevenWeightCap2974 j := by
    by_contra! hLarge
    have hyExp : minimumLargeElevenWeightCap2974 j + 1 ≤ padicValNat 11 (y + 1) := by
      omega
    have hzExp : minimumLargeElevenWeightCap2974 j + 1 ≤ padicValNat 11 (z + 1) := by
      omega
    have hyPow : D ∣ y + 1 := (pow_dvd_pow 11 hyExp).trans pow_padicValNat_dvd
    have hzPow : D ∣ z + 1 := (pow_dvd_pow 11 hzExp).trans pow_padicValNat_dvd
    have hyZero := Nat.modEq_zero_iff_dvd.mpr hyPow
    have hzZero := Nat.modEq_zero_iff_dvd.mpr hzPow
    have hShift : (y + 1) * (z + 1) ≡ (y + 1) + (z + 1) [MOD D] :=
      (hyZero.mul hzZero).trans (hyZero.add hzZero).symm
    have hExpanded : y * z + ((y + 1) + (z + 1)) ≡ 1 + ((y + 1) + (z + 1)) [MOD D] := by
      convert hShift.add_right 1 using 1 <;> ring
    have hOne : y * z ≡ 1 [MOD D] := hExpanded.add_right_cancel' _
    have hSeedResidue : dividedElevenSeed2974 ≡ s [MOD D] := by
      rw [hY]
      simpa only [one_mul] using hOne.mul_right s
    have hSeedEquation : 122 * dividedElevenSeed2974 = 1 + 11 ^ 2974 := by decide +kernel
    have hNormalized : 122 * dividedElevenSeed2974 ≡ 1 [MOD D] := by
      rw [hSeedEquation]
      have hEleven : D ∣ 11 ^ 2974 := pow_dvd_pow 11 hExp
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hEleven).add_left 1
    have hReduced : 1 ≡ 122 * s [MOD D] := hNormalized.symm.trans (hSeedResidue.mul_left 122)
    have hDiv : D ∣ 122 * s - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 122 * s)).mp hReduced
    have hLower := Nat.le_of_dvd (by omega : 0 < 122 * s - 1) hDiv
    have hUpper := Nat.sub_le_sub_right (Nat.mul_le_mul_left 122 hs) 1
    exact hCut.not_ge (hLower.trans hUpper)
  have hHigh : largeElevenWeightFloor2974 k j smallWeight terminalWeight ≤
      padicValNat 11 (y + 1) ∨ largeElevenWeightFloor2974 k j smallWeight terminalWeight ≤
      padicValNat 11 (z + 1) := by
    unfold largeElevenWeightFloor2974
    rcases hOneSmall with hySmall | hzSmall <;> omega
  rcases hHigh with hyHigh | hzHigh
  · exact Or.inl ((pow_dvd_pow 11 hyHigh).trans pow_padicValNat_dvd)
  · exact Or.inr ((pow_dvd_pow 11 hzHigh).trans pow_padicValNat_dvd)

#print axioms terminal_eleven_weight_eq_at_2974
#print axioms large_eleven_seed_successor_high2974

end OMA.Erdos1052Z11HighElevenSeedSuccessor2974
