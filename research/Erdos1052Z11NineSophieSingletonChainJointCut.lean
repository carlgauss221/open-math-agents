import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSophieSingletonChainJointCut

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 30000

private theorem joint_cut_checked :
    (2440 * (10 : ℕ) ^ 508) ^ 2 * 11 ^ 4980 * 2 ^ (2 * (12719 - 383)) ≤ 11 ^ 13094 := by
  decide +kernel

/-- Combining the eleven children and the binary chain before bounding the
ordinary cofactors forces a larger binary half-index. -/
theorem sophie_singleton_chain_joint_cut {u R e qY qB CY CB : ℕ}
    (hu : 19646 ≤ 2 * u) (he : 13094 ≤ e) (hBudget : qY + qB ≤ 2 * u - 384)
    (hCap : CY * CB ≤ 10 ^ 508) (hR : 2 ^ (u - 1) ≤ R)
    (hEleven : (11 : ℕ) ^ e < (244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980)
    (hChain : R ≤ 10 * CB * 11 ^ 2000 * 2 ^ qB) : 12720 ≤ u := by
  have hLeading : (2 : ℕ) ^ (2 * (u - 1)) ≤ R ^ 2 := by
    rw [Nat.mul_comm 2 (u - 1), pow_mul]
    simpa only [pow_two] using Nat.mul_le_mul hR hR
  have hRPos : 0 < R := (Nat.pow_pos (by decide : 0 < (2 : ℕ))).trans_le hR
  have hSquare : R ^ 2 ≤ (10 * CB * 11 ^ 2000 * 2 ^ qB) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hChain hChain
  have hCoeff : (244 * CY) ^ 2 * (10 * CB) ^ 2 = (2440 * (CY * CB)) ^ 2 := by
    rw [← mul_pow]
    congr 1
    ring
  have hElevenPowers : (11 : ℕ) ^ 980 * (11 ^ 2000) ^ 2 = 11 ^ 4980 := by
    rw [← pow_mul, ← pow_add]
  have hBinaryPowers : (2 : ℕ) ^ (2 * qY) * (2 ^ qB) ^ 2 = 2 ^ (2 * (qY + qB)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hCoeffCap : (2440 * (CY * CB)) ^ 2 ≤ (2440 * (10 : ℕ) ^ 508) ^ 2 := by
    have h := Nat.mul_le_mul_left 2440 hCap
    simpa only [pow_two] using Nat.mul_le_mul h h
  have hScaled : (11 : ℕ) ^ e * 2 ^ (2 * (u - 1)) <
      (2440 * 10 ^ 508) ^ 2 * 11 ^ 4980 * 2 ^ (2 * (2 * u - 384)) := calc
    _ ≤ 11 ^ e * R ^ 2 := Nat.mul_le_mul_left _ hLeading
    _ < ((244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980) * R ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hEleven (Nat.pow_pos hRPos)
    _ ≤ ((244 * CY) ^ 2 * 2 ^ (2 * qY) * 11 ^ 980) * (10 * CB * 11 ^ 2000 * 2 ^ qB) ^ 2 :=
      Nat.mul_le_mul_left _ hSquare
    _ = ((244 * CY) ^ 2 * (10 * CB) ^ 2) * (11 ^ 980 * (11 ^ 2000) ^ 2) *
        (2 ^ (2 * qY) * (2 ^ qB) ^ 2) := by
      have hShuffle (a b c d f g : ℕ) :
          (a * b * c) * (d * f * g) = (a * d) * (c * f) * (b * g) := by ac_rfl
      rw [mul_pow (10 * CB * 11 ^ 2000) (2 ^ qB), mul_pow (10 * CB) (11 ^ 2000)]
      exact hShuffle _ _ _ _ _ _
    _ = (2440 * (CY * CB)) ^ 2 * 11 ^ 4980 * 2 ^ (2 * (qY + qB)) := by
      rw [hCoeff, hElevenPowers, hBinaryPowers]
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hCoeffCap)
      (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left 2 hBudget))
  have hExp : 2 * (2 * u - 384) = 2 * (u - 383) + 2 * (u - 1) := by
    have hLarge := hu
    omega
  have hCancel : (11 : ℕ) ^ e < (2440 * 10 ^ 508) ^ 2 * 11 ^ 4980 * 2 ^ (2 * (u - 383)) := by
    by_contra! hNot
    have hLower := Nat.mul_le_mul_right ((2 : ℕ) ^ (2 * (u - 1))) hNot
    exact Nat.not_lt_of_ge hLower (by simpa only [hExp, pow_add, Nat.mul_assoc] using hScaled)
  by_contra! hNot
  have huCap : u ≤ 12719 := by omega
  have hBinaryCap : (2 : ℕ) ^ (2 * (u - 383)) ≤ 2 ^ (2 * (12719 - 383)) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right huCap 383))
  have hLower : (11 : ℕ) ^ 13094 ≤ 11 ^ e :=
    Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he
  exact Nat.not_lt_of_ge ((Nat.mul_le_mul_left _ hBinaryCap).trans (joint_cut_checked.trans hLower)) hCancel

#print axioms sophie_singleton_chain_joint_cut

end OMA.Erdos1052Z11NineSophieSingletonChainJointCut
