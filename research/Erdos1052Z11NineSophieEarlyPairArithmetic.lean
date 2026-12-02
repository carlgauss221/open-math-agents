import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineSophieEarlyPairArithmetic

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 3000

/-- In the short window, a weight of at least 410 would determine
the other prime factor by a residue, which fails divisibility. -/
theorem early_two_factor_eleven_weight_le_409 {Q p q k D : ℕ}
    (hQ : Q = p * q) (hShape : q + 1 = 2 * 11 ^ k * D)
    (hSize : Q < (11 ^ 410 - 1) * 11 ^ 410)
    (hNo : Q % (((11 ^ 410 - Q % 11 ^ 410) % 11 ^ 410)) ≠ 0) :
    k ≤ 409 := by
  by_contra! hk
  let M : ℕ := 11 ^ 410
  have hM : 0 < M := Nat.pow_pos (by decide)
  have hDvd : M ∣ q + 1 := by
    rw [hShape]
    exact ((pow_dvd_pow 11 (show 410 ≤ k by omega)).mul_left 2).mul_right D
  have hqLo : M - 1 ≤ q := by
    have hLow := Nat.le_of_dvd (Nat.succ_pos q) hDvd
    omega
  have hpHi : p < M := by
    by_contra! hp
    have hLower : (M - 1) * M ≤ q * p := Nat.mul_le_mul hqLo hp
    rw [Nat.mul_comm q p, ← hQ] at hLower
    exact hSize.not_ge hLower
  have hpCong : p + Q ≡ 0 [MOD M] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hShift : p * (q + 1) = p + Q := by
      rw [Nat.mul_add, Nat.mul_one, ← hQ, Nat.add_comm]
    exact hShift ▸ hDvd.mul_left p
  have hRho := (Nat.mod_modEq Q M).add_left (M - Q % M)
  rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt Q hM))] at hRho
  have hOther : (M - Q % M) + Q ≡ 0 [MOD M] :=
    hRho.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M))
  have hMatch := Nat.ModEq.add_right_cancel' Q (hpCong.trans hOther.symm)
  change p % M = (M - Q % M) % M at hMatch
  rw [Nat.mod_eq_of_lt hpHi] at hMatch
  exact hNo (hMatch ▸ Nat.mod_eq_zero_of_dvd (hQ ▸ dvd_mul_right p q))

/-- The product of the ordinary cofactors in a two-factor block
leaves a bound on the joint product of the other ordinary cofactors. -/
theorem other_cofactor_bound_of_two_factor_block {u uLo p q j k A D Z J C : ℕ}
    (hu : uLo ≤ u) (hj : j + k ≤ J)
    (hP : p + 1 = 2 * 11 ^ j * A) (hQ : q + 1 = 2 * 11 ^ k * D)
    (hLower : (2 : ℕ) ^ (u - 1) ≤ 5 * (p * q))
    (hJoint : A * D * Z ≤ 10 ^ 508)
    (hCut : 20 * (11 : ℕ) ^ J * 10 ^ 508 ≤ 2 ^ (uLo - 1) * C) :
    Z ≤ C := by
  have hPair : p * q ≤ 4 * 11 ^ J * (A * D) := calc
    _ ≤ (p + 1) * (q + 1) := Nat.mul_le_mul (Nat.le_succ p) (Nat.le_succ q)
    _ = 4 * 11 ^ (j + k) * (A * D) := by
      rw [hP, hQ, pow_add]
      rw [← (by decide : (2 : ℕ) * 2 = 4)]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hj))
  have hTwo : (2 : ℕ) ^ (uLo - 1) ≤ 2 ^ (u - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le_sub_right hu 1)
  have hRange : (2 : ℕ) ^ (uLo - 1) * Z ≤ 2 ^ (uLo - 1) * C := calc
    _ ≤ 2 ^ (u - 1) * Z := Nat.mul_le_mul_right _ hTwo
    _ ≤ 5 * (p * q) * Z := Nat.mul_le_mul_right _ hLower
    _ ≤ 5 * (4 * 11 ^ J * (A * D)) * Z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPair)
    _ = 20 * 11 ^ J * (A * D * Z) := by
      rw [← (by decide : (5 : ℕ) * 4 = 20)]
      ac_rfl
    _ ≤ 20 * 11 ^ J * 10 ^ 508 := Nat.mul_le_mul_left _ hJoint
    _ ≤ _ := hCut
  exact Nat.le_of_mul_le_mul_left hRange (Nat.pow_pos Nat.zero_lt_two)

#print axioms early_two_factor_eleven_weight_le_409
#print axioms other_cofactor_bound_of_two_factor_block

end OMA.Erdos1052Z11NineSophieEarlyPairArithmetic
