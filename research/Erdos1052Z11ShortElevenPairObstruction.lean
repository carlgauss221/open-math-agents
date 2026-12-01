import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum

namespace OMA.Erdos1052Z11ShortElevenPairObstruction

set_option exponentiation.threshold 5000

theorem short_eleven_pair_seed_bounds {e : ℕ} (he : e = 1138 ∨ e = 1174) :
    let Y := (1 + 11 ^ e) / 122
    0 < Y ∧ 8 * Y ≤ 2 ^ 4058 ∧ 2 ^ 655 < Y % 2 ^ 700 := by
  rcases he with rfl | rfl <;> decide +kernel

/-- Two high-weight factors of the same eleven successor would force the
normalized seed to have a residue below the checked value. -/
theorem short_eleven_pair_impossible {e d y p q u v : ℕ}
    (he : e = 1138 ∨ e = 1174) (hSum : 3403 ≤ u + v) (hu : 700 ≤ u) (hv : 700 ≤ v)
    (hSeed : d * y = (1 + 11 ^ e) / 122) (hPair : p * q ∣ y + 1)
    (hpWeight : (2 : ℕ) ^ u ∣ p + 1) (hqWeight : (2 : ℕ) ^ v ∣ q + 1) : False := by
  let Y := (1 + 11 ^ e) / 122
  let M := (2 : ℕ) ^ 700
  change d * y = Y at hSeed
  obtain ⟨hYPos, hYCap, hYResidue⟩ := short_eleven_pair_seed_bounds he
  change 0 < Y at hYPos
  change 8 * Y ≤ 2 ^ 4058 at hYCap
  change 2 ^ 655 < Y % M at hYResidue
  have hyPos : 0 < y := Nat.pos_of_ne_zero fun hy => by
    rw [hy, Nat.mul_zero] at hSeed
    exact hYPos.ne' hSeed.symm
  have hdCap : d ≤ Y := (Nat.le_mul_of_pos_right _ hyPos).trans_eq hSeed
  obtain ⟨c, hc⟩ := hPair
  have hcPos : 0 < c := Nat.pos_of_ne_zero fun hcZero => by
    rw [hcZero, Nat.mul_zero] at hc
    omega
  have hProduct : (d * c) * (p * q) = Y + d := calc
    _ = d * ((p * q) * c) := by ac_rfl
    _ = d * (y + 1) := congrArg (d * ·) hc.symm
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, hSeed]
  have hPowerCap {a w : ℕ} (hw : 1 ≤ w) (hd : (2 : ℕ) ^ w ∣ a + 1) :
      (2 : ℕ) ^ w ≤ 2 * a := by
    have hLo : 2 ≤ (2 : ℕ) ^ w := Nat.pow_le_pow_right Nat.zero_lt_two hw
    have hHi := Nat.le_of_dvd (Nat.succ_pos a) hd
    omega
  have hWeight : (2 : ℕ) ^ (u + v) ≤ 4 * (p * q) := by
    rw [pow_add, show (4 : ℕ) = 2 * 2 by decide, mul_mul_mul_comm]
    exact Nat.mul_le_mul (hPowerCap (by omega) hpWeight) (hPowerCap (by omega) hqWeight)
  have hScaled : (d * c) * (2 : ℕ) ^ (u + v) ≤ 2 ^ 655 * 2 ^ (u + v) := calc
    _ ≤ (d * c) * (4 * (p * q)) := Nat.mul_le_mul_left _ hWeight
    _ = 4 * (Y + d) := by rw [mul_left_comm, hProduct]
    _ ≤ 8 * Y := by omega
    _ ≤ 2 ^ 4058 := hYCap
    _ ≤ 2 ^ (655 + (u + v)) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    _ = _ := pow_add _ _ _
  have hDC : d * c ≤ (2 : ℕ) ^ 655 :=
    Nat.le_of_mul_le_mul_right hScaled (Nat.pow_pos (by decide))
  have hpPower : M ∣ p + 1 := (pow_dvd_pow 2 hu).trans hpWeight
  have hqPower : M ∣ q + 1 := (pow_dvd_pow 2 hv).trans hqWeight
  have hPairMod : p * q ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff (p * q) 1 M).mp
    have hpCast := (ZMod.natCast_eq_zero_iff (p + 1) M).mpr hpPower
    have hqCast := (ZMod.natCast_eq_zero_iff (q + 1) M).mpr hqPower
    push_cast at hpCast hqCast ⊢
    rw [eq_neg_of_add_eq_zero_left hpCast, eq_neg_of_add_eq_zero_left hqCast]
    simp
  have hCorrection : d * (c - 1) ≡ Y [MOD M] := by
    apply Nat.ModEq.add_right_cancel' d
    calc
      _ = d * ((c - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = d * c := by rw [Nat.sub_add_cancel (by omega : 1 ≤ c)]
      _ ≡ (d * c) * (p * q) [MOD M] := by
        simpa only [mul_one] using hPairMod.symm.mul_left (d * c)
      _ = Y + d := hProduct
  have hCorrectionCap : d * (c - 1) ≤ (2 : ℕ) ^ 655 :=
    (Nat.mul_le_mul_left d (Nat.sub_le c 1)).trans hDC
  have hCorrectionLt : d * (c - 1) < M := hCorrectionCap.trans_lt (by decide +kernel)
  change d * (c - 1) % M = Y % M at hCorrection
  rw [Nat.mod_eq_of_lt hCorrectionLt] at hCorrection
  exact hYResidue.not_ge (hCorrection ▸ hCorrectionCap)

#print axioms short_eleven_pair_seed_bounds
#print axioms short_eleven_pair_impossible

end OMA.Erdos1052Z11ShortElevenPairObstruction
