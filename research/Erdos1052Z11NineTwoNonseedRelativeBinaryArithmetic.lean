import Erdos1052Z11ElevenSeedPositiveCorrection
import Erdos1052Z11NineTwoNonseedRelativeBinaryCheck
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryArithmetic

open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)
open OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryCheck (relativeBinaryGapCheck)

set_option Elab.async false
set_option maxRecDepth 4000

/-- The product equation and a gap to the next multiple bound the binary successor weight. -/
theorem binary_weight_lt_of_gap {Q A r s B : ℕ}
    (hRaw : 244 * A * r * s = Q + 123)
    (hGap : Q + 123 <
      (4 * (2 : ℕ) ^ B - Q % (4 * (2 : ℕ) ^ B) - 123) * ((2 : ℕ) ^ B - 1)) :
    padicValNat 2 (s + 1) < B := by
  let W := (2 : ℕ) ^ B
  let C := 244 * A * r
  let M := 4 * W
  let d := M - Q % M
  change C * s = Q + 123 at hRaw
  change Q + 123 < (d - 123) * (W - 1) at hGap
  by_contra! hWeight
  have hSDvd : W ∣ s + 1 := (pow_dvd_pow 2 hWeight).trans pow_padicValNat_dvd
  have hSGe : W - 1 ≤ s := by
    have hLe := Nat.le_of_dvd (Nat.succ_pos s) hSDvd
    omega
  have hProduct : C * s < (d - 123) * s := calc
    C * s = Q + 123 := hRaw
    _ < (d - 123) * (W - 1) := hGap
    _ ≤ (d - 123) * s := Nat.mul_le_mul_left _ hSGe
  have hC : C < d - 123 := Nat.lt_of_mul_lt_mul_right hProduct
  have hSmall : C + 123 < d := by omega
  have hClear : Q % M + (C + 123) < M := by
    change C + 123 < M - Q % M at hSmall
    omega
  have hFour : 4 ∣ C := ((by decide : 4 ∣ (244 : ℕ)).mul_right A).mul_right r
  have hShift : C * (s + 1) = Q + (C + 123) := by
    rw [Nat.mul_add, Nat.mul_one, hRaw]
    omega
  have hDiv : M ∣ Q + (C + 123) := by
    rw [← hShift]
    exact mul_dvd_mul hFour hSDvd
  exact positive_correction_not_dvd (Nat.add_pos_right _ (by decide : 0 < 123))
    (Nat.le_refl _) hClear hDiv

/-- A checked gap converts the numerical cutoff to a bound in terms of the eleven half-index. -/
theorem binary_weight_le_log_of_checked_gap {t B A r s : ℕ}
    (hCheck : relativeBinaryGapCheck t B = true)
    (hRaw : 244 * A * r * s = ((11 : ℕ) ^ t) ^ 2 + 123) :
    padicValNat 2 (s + 1) ≤ ((11 : ℕ) ^ t).log2 + 5 := by
  let q := (11 : ℕ) ^ t
  have hProof : 6 ≤ B ∧ (2 : ℕ) ^ (B - 6) ≤ q ∧
      q ^ 2 + 123 < (4 * 2 ^ B - q ^ 2 % (4 * 2 ^ B) - 123) * (2 ^ B - 1) :=
    of_decide_eq_true hCheck
  have hLog : B - 6 ≤ q.log2 :=
    (Nat.le_log2 (pow_ne_zero _ (by decide : (11 : ℕ) ≠ 0))).mpr hProof.2.1
  have hWeight := binary_weight_lt_of_gap hRaw hProof.2.2
  change padicValNat 2 (s + 1) ≤ q.log2 + 5
  omega

#print axioms binary_weight_lt_of_gap
#print axioms binary_weight_le_log_of_checked_gap

end OMA.Erdos1052Z11NineTwoNonseedRelativeBinaryArithmetic
