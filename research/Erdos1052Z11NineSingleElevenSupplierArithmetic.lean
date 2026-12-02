import Erdos1052OddIndexPowerDivisibility
import Erdos1052Z11ElevenSeedPositiveCorrection
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NineSingleElevenSupplierArithmetic

open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)

set_option Elab.async false
set_option exponentiation.threshold 10000

theorem eleven_half_index_le_245_of_small_successor {t A : ℕ}
    (hA : A ≤ 10 ^ 508) (hShape : (1 + 11 ^ (2 * t)) / 122 + 1 = 2 * A) :
    t ≤ 245 := by
  by_contra! ht
  have hPower : (11 : ℕ) ^ 492 ≤ 11 ^ (2 * t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hDivBound : (1 + (11 : ℕ) ^ (2 * t)) / 122 < 2 * 10 ^ 508 :=
    (Nat.lt_succ_self _).trans_le (hShape.trans_le (Nat.mul_le_mul_left 2 hA))
  have hRawBound := (Nat.div_lt_iff_lt_mul (by decide : 0 < (122 : ℕ))).mp hDivBound
  have hCut : (2 * (10 : ℕ) ^ 508) * 122 ≤ 1 + 11 ^ 492 := by decide +kernel
  exact (hCut.trans (Nat.add_le_add_left hPower 1)).not_gt hRawBound

/-- The successor of the sole supplied large nonseed has the corresponding
positive correction, with a factor four from the denominator. -/
theorem single_eleven_successor_weight_lt {e A r k cap : ℕ}
    (he : e % 4 = 2) (hA : A ≤ cap)
    (hShape : (1 + (11 : ℕ) ^ e) / 122 + 1 = 2 * A * r)
    (hClear : (11 : ℕ) ^ e % 2 ^ (k + 2) + (244 * cap + 123) < 2 ^ (k + 2)) :
    padicValNat 2 (r + 1) < k := by
  have h122 : (122 : ℕ) ∣ 1 + 11 ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he (by decide : Odd 1) (one_dvd _))
  have hRaw := Nat.mul_div_cancel' h122
  have hScaled : 244 * A * r = 11 ^ e + 123 := calc
    _ = 122 * (2 * A * r) := by ring
    _ = 122 * ((1 + 11 ^ e) / 122 + 1) := congrArg (122 * ·) hShape.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hRaw]; omega
  have hCorrection : 244 * A * (r + 1) = 11 ^ e + (244 * A + 123) := by
    rw [Nat.mul_add, Nat.mul_one, hScaled]
    omega
  by_contra! hWeight
  have hWeightDiv : (2 : ℕ) ^ k ∣ r + 1 :=
    (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  have hFour : (2 : ℕ) ^ 2 ∣ 244 * A := (by decide : 2 ^ 2 ∣ (244 : ℕ)).mul_right A
  have hDiv : (2 : ℕ) ^ (k + 2) ∣ 11 ^ e + (244 * A + 123) := by
    rw [← hCorrection, Nat.add_comm k 2, pow_add]
    exact mul_dvd_mul hFour hWeightDiv
  have hCap := Nat.add_le_add_right (Nat.mul_le_mul_left 244 hA) 123
  exact positive_correction_not_dvd (by omega : 0 < 244 * A + 123) hCap hClear hDiv

#print axioms eleven_half_index_le_245_of_small_successor
#print axioms single_eleven_successor_weight_lt

end OMA.Erdos1052Z11NineSingleElevenSupplierArithmetic
