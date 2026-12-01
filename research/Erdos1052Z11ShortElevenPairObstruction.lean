import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum

namespace OMA.Erdos1052Z11ShortElevenPairObstruction

set_option exponentiation.threshold 5000

/-- The two successor factors give a small representative of the residue
of the normalized seed. -/
private theorem two_successor_factors_excluded {Y d y p q u v a b : ℕ}
    (ha : 1 ≤ a) (hu : a ≤ u) (hv : a ≤ v)
    (hYPos : 0 < Y) (hYCap : 8 * Y ≤ 2 ^ (b + (u + v)))
    (hYResidue : 2 ^ b < Y % 2 ^ a)
    (hSeed : d * y = Y) (hPair : p * q ∣ y + 1)
    (hpWeight : (2 : ℕ) ^ u ∣ p + 1) (hqWeight : (2 : ℕ) ^ v ∣ q + 1) : False := by
  let M := (2 : ℕ) ^ a
  change 2 ^ b < Y % M at hYResidue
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
  have hPowerCap {x w : ℕ} (hw : 1 ≤ w) (hd : (2 : ℕ) ^ w ∣ x + 1) :
      (2 : ℕ) ^ w ≤ 2 * x := by
    have hLo : 2 ≤ (2 : ℕ) ^ w := Nat.pow_le_pow_right Nat.zero_lt_two hw
    have hHi := Nat.le_of_dvd (Nat.succ_pos x) hd
    omega
  have hWeight : (2 : ℕ) ^ (u + v) ≤ 4 * (p * q) := by
    rw [pow_add, show (4 : ℕ) = 2 * 2 by decide, mul_mul_mul_comm]
    exact Nat.mul_le_mul (hPowerCap (ha.trans hu) hpWeight) (hPowerCap (ha.trans hv) hqWeight)
  have hScaled : (d * c) * (2 : ℕ) ^ (u + v) ≤ 2 ^ b * 2 ^ (u + v) := calc
    _ ≤ (d * c) * (4 * (p * q)) := Nat.mul_le_mul_left _ hWeight
    _ = 4 * (Y + d) := by rw [mul_left_comm, hProduct]
    _ ≤ 8 * Y := by omega
    _ ≤ 2 ^ (b + (u + v)) := hYCap
    _ = _ := pow_add _ _ _
  have hDC : d * c ≤ (2 : ℕ) ^ b :=
    Nat.le_of_mul_le_mul_right hScaled (Nat.pow_pos Nat.zero_lt_two)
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
  have hCorrectionCap : d * (c - 1) ≤ (2 : ℕ) ^ b :=
    (Nat.mul_le_mul_left d (Nat.sub_le c 1)).trans hDC
  have hCorrectionLt : d * (c - 1) < M :=
    hCorrectionCap.trans_lt (hYResidue.trans (Nat.mod_lt _ (Nat.pow_pos Nat.zero_lt_two)))
  change d * (c - 1) % M = Y % M at hCorrection
  rw [Nat.mod_eq_of_lt hCorrectionLt] at hCorrection
  exact hYResidue.not_ge (hCorrection ▸ hCorrectionCap)

theorem short_eleven_pair_seed_bounds {e : ℕ} (he : e = 1138 ∨ e = 1174) :
    let Y := (1 + 11 ^ e) / 122
    0 < Y ∧ 8 * Y ≤ 2 ^ 4058 ∧ 2 ^ 655 < Y % 2 ^ 700 := by
  rcases he with rfl | rfl <;> decide +kernel

/-- Both high-weight factors cannot divide the same eleven successor
at exponent 1138 or 1174. -/
theorem short_eleven_pair_impossible {e d y p q u v : ℕ}
    (he : e = 1138 ∨ e = 1174) (hSum : 3403 ≤ u + v) (hu : 700 ≤ u) (hv : 700 ≤ v)
    (hSeed : d * y = (1 + 11 ^ e) / 122) (hPair : p * q ∣ y + 1)
    (hpWeight : (2 : ℕ) ^ u ∣ p + 1) (hqWeight : (2 : ℕ) ^ v ∣ q + 1) : False := by
  obtain ⟨hPos, hCap, hResidue⟩ := short_eleven_pair_seed_bounds he
  have hScale : (2 : ℕ) ^ 4058 ≤ 2 ^ (655 + (u + v)) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact two_successor_factors_excluded (by decide) hu hv hPos (hCap.trans hScale)
    hResidue hSeed hPair hpWeight hqWeight

theorem four_eleven_pair_seed_bounds {e : ℕ} (he : e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914) :
    let Y := (1 + 11 ^ e) / 122
    0 < Y ∧ Y ≤ 2 ^ 3155 ∧ 2 ^ 714 < Y % 2 ^ 800 := by
  rcases he with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Both high-weight factors cannot divide the same eleven successor
at any of the four listed smaller exponents. -/
theorem four_eleven_pair_impossible {e d y p q u v : ℕ}
    (he : e = 838 ∨ e = 842 ∨ e = 898 ∨ e = 914)
    (hSum : 2444 ≤ u + v) (hu : 800 ≤ u) (hv : 800 ≤ v)
    (hSeed : d * y = (1 + 11 ^ e) / 122) (hPair : p * q ∣ y + 1)
    (hpWeight : (2 : ℕ) ^ u ∣ p + 1) (hqWeight : (2 : ℕ) ^ v ∣ q + 1) : False := by
  obtain ⟨hPos, hCap, hResidue⟩ := four_eleven_pair_seed_bounds he
  have hScale : 8 * ((1 + 11 ^ e) / 122) ≤ 2 ^ (714 + (u + v)) := calc
    _ ≤ 8 * 2 ^ 3155 := Nat.mul_le_mul_left 8 hCap
    _ = 2 ^ 3158 := (pow_add (2 : ℕ) 3 3155).symm
    _ ≤ _ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact two_successor_factors_excluded (by decide) hu hv hPos hScale
    hResidue hSeed hPair hpWeight hqWeight

#print axioms short_eleven_pair_seed_bounds
#print axioms short_eleven_pair_impossible
#print axioms four_eleven_pair_seed_bounds
#print axioms four_eleven_pair_impossible

end OMA.Erdos1052Z11ShortElevenPairObstruction
