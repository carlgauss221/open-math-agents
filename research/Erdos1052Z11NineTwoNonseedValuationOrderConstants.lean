import Erdos1052Z11ElevenSeedPositiveCorrection
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NineTwoNonseedValuationOrderConstants

open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)

set_option Elab.async false
set_option exponentiation.threshold 50000

/-- A partner with both small successor weights bounds the other binary weight. -/
theorem large_binary_weight_le_5118_of_small_partner {e r s A F k : ℕ}
    (hCap : A * F ≤ 10 ^ 508) (hSmallB : padicValNat 2 (s + 1) ≤ 1712) (hSmallJ : k ≤ 490)
    (hShape : s + 1 = 2 ^ (padicValNat 2 (s + 1)) * 11 ^ k * F)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hResidue : (11 : ℕ) ^ e % 2 ^ 5121 + (244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 490 + 123) < 2 ^ 5121) :
    padicValNat 2 (r + 1) ≤ 5118 := by
  have hCorrection : 244 * A * s * (r + 1) = 11 ^ e + (244 * A * s + 123) := calc
    _ = 244 * A * r * s + 244 * A * s := by ring
    _ = _ := by rw [hRaw]; ac_rfl
  have hs : s ≤ 2 ^ (padicValNat 2 (s + 1)) * 11 ^ k * F :=
    (Nat.le_succ s).trans hShape.le
  have hWeights : (2 : ℕ) ^ (padicValNat 2 (s + 1)) * 11 ^ k ≤ 2 ^ 1712 * 11 ^ 490 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hSmallB)
      (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hSmallJ)
  have hScaled : 244 * A * s ≤ 244 * 10 ^ 508 * 2 ^ 1712 * 11 ^ 490 := calc
    _ ≤ 244 * A * (2 ^ (padicValNat 2 (s + 1)) * 11 ^ k * F) :=
      Nat.mul_le_mul_left (244 * A) hs
    _ = 244 * ((A * F) * (2 ^ (padicValNat 2 (s + 1)) * 11 ^ k)) := by ac_rfl
    _ ≤ 244 * (10 ^ 508 * (2 ^ 1712 * 11 ^ 490)) :=
      Nat.mul_le_mul_left 244 (Nat.mul_le_mul hCap hWeights)
    _ = _ := by ac_rfl
  by_contra! hWeight
  have hr : (2 : ℕ) ^ 5119 ∣ r + 1 := (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  have hFour : (2 : ℕ) ^ 2 ∣ 244 * A * s :=
    ((by decide : (2 : ℕ) ^ 2 ∣ 244).mul_right A).mul_right s
  have hDiv : (2 : ℕ) ^ 5121 ∣ 11 ^ e + (244 * A * s + 123) := by
    rw [← hCorrection]
    change (2 : ℕ) ^ (2 + 5119) ∣ 244 * A * s * (r + 1)
    rw [pow_add]
    exact mul_dvd_mul hFour hr
  exact positive_correction_not_dvd (Nat.add_pos_right _ (by decide : 0 < 123))
    (Nat.add_le_add_right hScaled 123) hResidue hDiv

private theorem binary_lower_cut_of_eleven_power {m e k L lower : ℕ}
    (hLowerMod : lower % 4 = 2)
    (hCut : (244 * 10 ^ k) ^ 2 * 2 ^ (2 * (lower - 4 - 386)) * 11 ^ (2 * L) ≤ (11 : ℕ) ^ 10002)
    (hm4 : m % 4 = 2) (he : 10002 ≤ e)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ k) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * L)) :
    lower ≤ m := by
  by_contra! hm
  have hmLe : m ≤ lower - 4 := by omega
  have hBinary : (2 : ℕ) ^ (2 * (m - 386)) ≤ 2 ^ (2 * (lower - 4 - 386)) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hmLe 386))
  have hUpper := Nat.mul_le_mul_right (11 ^ (2 * L))
    (Nat.mul_le_mul_left ((244 * 10 ^ k) ^ 2) hBinary)
  have hEleven : (11 : ℕ) ^ 10002 ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  exact (Nat.not_lt_of_ge (hUpper.trans (hCut.trans hEleven))) hPower

private theorem common_binary_cut_checked :
    (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (14294 - 386)) * 11 ^ (2 * 490) ≤ (11 : ℕ) ^ 10002 := by
  decide +kernel

private theorem far_binary_cut_checked :
    (244 * 10 ^ 487) ^ 2 * 2 ^ (2 * (14438 - 386)) * 11 ^ (2 * 469) ≤ (11 : ℕ) ^ 10002 := by
  decide +kernel

/-- The common eleven power bound forces the binary exponent above 14294. -/
theorem binary_ge_14298_of_eleven_power {m e : ℕ}
    (hm4 : m % 4 = 2) (he : 10002 ≤ e)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * 490)) :
    14298 ≤ m :=
  binary_lower_cut_of_eleven_power (k := 508) (L := 490) (lower := 14298)
    (by decide) common_binary_cut_checked hm4 he hPower

/-- The far cofactor and eleven weight bounds force the sharper binary cut. -/
theorem binary_ge_14442_of_eleven_power {m e : ℕ}
    (hm4 : m % 4 = 2) (he : 10002 ≤ e)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 487) ^ 2 * 2 ^ (2 * (m - 386)) * 11 ^ (2 * 469)) :
    14442 ≤ m :=
  binary_lower_cut_of_eleven_power (k := 487) (L := 469) (lower := 14442)
    (by decide) far_binary_cut_checked hm4 he hPower

#print axioms large_binary_weight_le_5118_of_small_partner
#print axioms binary_ge_14298_of_eleven_power
#print axioms binary_ge_14442_of_eleven_power

end OMA.Erdos1052Z11NineTwoNonseedValuationOrderConstants
