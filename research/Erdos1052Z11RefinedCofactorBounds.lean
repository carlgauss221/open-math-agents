import Erdos1052Z11HighElevenSeedSuccessorEarly

/-! Bounds on the two large eleven-seed successors and their cofactor. -/

namespace OMA.Erdos1052Z11RefinedCofactorBounds

open OMA.Erdos1052Z11DividedLatticeData2974
open OMA.Erdos1052Z11HighElevenSeedSuccessorEarly (earlyLargeElevenWeightFloor)

/-- The normalized seed equation forces one large factor to carry the remaining eleven weight. -/
theorem large_eleven_seed_successor_high_of_equation {e k j smallWeight terminalWeight y z s : ℕ}
    (hExp : minimumLargeElevenWeightCap2974 j + 1 ≤ e)
    (hSeedEquation : 122 * ((1 + 11 ^ e) / 122) = 1 + 11 ^ e)
    (hj : j ≤ 4) (hsPos : 0 < s) (hs : s ≤ smallElevenSeedProductCap2974 j)
    (hY : (1 + 11 ^ e) / 122 = y * z * s)
    (hTotal : e ≤ binaryElevenCapForCount2974 (k - j) + smallWeight + terminalWeight +
      padicValNat 11 (y + 1) + padicValNat 11 (z + 1)) :
    (11 : ℕ) ^ earlyLargeElevenWeightFloor e k j smallWeight terminalWeight ∣ y + 1 ∨
      (11 : ℕ) ^ earlyLargeElevenWeightFloor e k j smallWeight terminalWeight ∣ z + 1 := by
  let D := (11 : ℕ) ^ (minimumLargeElevenWeightCap2974 j + 1)
  have hCut : 122 * smallElevenSeedProductCap2974 j - 1 < D := by
    dsimp only [D]
    interval_cases j <;> decide +kernel
  have hOneSmall : padicValNat 11 (y + 1) ≤ minimumLargeElevenWeightCap2974 j ∨
      padicValNat 11 (z + 1) ≤ minimumLargeElevenWeightCap2974 j := by
    by_contra! hLarge
    have hyExp : minimumLargeElevenWeightCap2974 j + 1 ≤ padicValNat 11 (y + 1) := by omega
    have hzExp : minimumLargeElevenWeightCap2974 j + 1 ≤ padicValNat 11 (z + 1) := by omega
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

/-- The large eleven successor bounds its cofactor after division by the binary power. -/
theorem terminal_cofactor_product_le {Y A q y d z s a : ℕ} (hA : 0 < A)
    (hY : Y = y * d) (hLower : A * q ≤ y) (hd : d = z * s) (hz : (11 : ℕ) ^ a ∣ z + 1) :
    q * s * (11 ^ a - 1) ≤ Y / A := by
  have hzBound : (11 : ℕ) ^ a - 1 ≤ z := by
    simpa only [Nat.succ_sub_one] using Nat.sub_le_sub_right (Nat.le_of_dvd (Nat.succ_pos z) hz) 1
  apply (Nat.le_div_iff_mul_le hA).mpr
  calc
    q * s * (11 ^ a - 1) * A = (A * q) * ((11 ^ a - 1) * s) := by ac_rfl
    _ ≤ y * (z * s) := Nat.mul_le_mul hLower (Nat.mul_le_mul_right s hzBound)
    _ = Y := by rw [hY, hd]

#print axioms large_eleven_seed_successor_high_of_equation
#print axioms terminal_cofactor_product_le

end OMA.Erdos1052Z11RefinedCofactorBounds
