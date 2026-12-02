import Erdos1052Z11DividedLatticeData2974
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11HighElevenSeedSuccessorEarly

open OMA.Erdos1052Z11DividedLatticeData2974

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 9000

def earlyLargeElevenWeightFloor (e k j smallWeight terminalWeight : ℕ) : ℕ :=
  e - binaryElevenCapForCount2974 (k - j) - smallWeight - terminalWeight -
    minimumLargeElevenWeightCap2974 j

/-- If both large seed factors have high successor weights, their product is
one modulo a power of 11 that exceeds the normalized small cofactor. The
remaining eleven weight must therefore come from one large successor. -/
theorem large_eleven_seed_successor_high_early {e k j smallWeight terminalWeight y z s : ℕ}
    (he : e = 2998 ∨ e = 3022) (hj : j ≤ 4) (hsPos : 0 < s)
    (hs : s ≤ smallElevenSeedProductCap2974 j) (hY : (1 + 11 ^ e) / 122 = y * z * s)
    (hTotal : e ≤ binaryElevenCapForCount2974 (k - j) + smallWeight + terminalWeight +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1)) :
    (11 : ℕ) ^ earlyLargeElevenWeightFloor e k j smallWeight terminalWeight ∣ y + 1 ∨
      (11 : ℕ) ^ earlyLargeElevenWeightFloor e k j smallWeight terminalWeight ∣ z + 1 := by
  let D := (11 : ℕ) ^ (minimumLargeElevenWeightCap2974 j + 1)
  have hExp : minimumLargeElevenWeightCap2974 j + 1 ≤ e := by
    interval_cases j <;> simp [minimumLargeElevenWeightCap2974] <;> omega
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
    have hSeedResidue : (1 + 11 ^ e) / 122 ≡ s [MOD D] := by
      rw [hY]
      simpa only [one_mul] using hOne.mul_right s
    have hSeedEquation : 122 * ((1 + 11 ^ e) / 122) = 1 + 11 ^ e := by
      rcases he with he | he <;> rw [he] <;> decide +kernel
    have hNormalized : 122 * ((1 + 11 ^ e) / 122) ≡ 1 [MOD D] := by
      rw [hSeedEquation]
      have hEleven : D ∣ 11 ^ e := pow_dvd_pow 11 hExp
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hEleven).add_left 1
    have hReduced : 1 ≡ 122 * s [MOD D] := hNormalized.symm.trans (hSeedResidue.mul_left 122)
    have hDiv : D ∣ 122 * s - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 122 * s)).mp hReduced
    have hLower := Nat.le_of_dvd (by omega : 0 < 122 * s - 1) hDiv
    have hUpper := Nat.sub_le_sub_right (Nat.mul_le_mul_left 122 hs) 1
    exact hCut.not_ge (hLower.trans hUpper)
  have hHigh : earlyLargeElevenWeightFloor e k j smallWeight terminalWeight ≤
      padicValNat 11 (y + 1) ∨ earlyLargeElevenWeightFloor e k j smallWeight terminalWeight ≤
      padicValNat 11 (z + 1) := by
    unfold earlyLargeElevenWeightFloor
    rcases hOneSmall with hySmall | hzSmall <;> omega
  rcases hHigh with hyHigh | hzHigh
  · exact Or.inl ((pow_dvd_pow 11 hyHigh).trans pow_padicValNat_dvd)
  · exact Or.inr ((pow_dvd_pow 11 hzHigh).trans pow_padicValNat_dvd)

#print axioms large_eleven_seed_successor_high_early

end OMA.Erdos1052Z11HighElevenSeedSuccessorEarly
