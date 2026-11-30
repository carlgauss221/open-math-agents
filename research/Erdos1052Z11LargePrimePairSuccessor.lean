import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11LargePrimePairSuccessor

set_option exponentiation.threshold 806 in
/-- A small cofactor of the normalized eleven seed bounds the valuation of
the larger factor's successor. -/
theorem eleven_seed_successor_weight_le_776 {e c d : ℕ}
    (he : 777 ≤ e) (hd : d ≤ 10 ^ 806) (hEq : 1 + 11 ^ e = 122 * c * d) :
    padicValNat 11 (c + 1) ≤ 776 := by
  by_contra! hWeight
  have hDvd : (11 : ℕ) ^ 777 ∣ c + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero c)).2 hWeight
  have hPower : (11 : ℕ) ^ 777 ∣ 11 ^ e := Nat.pow_dvd_pow _ he
  have hSum : (122 * d) * (c + 1) = 11 ^ e + (122 * d + 1) := by
    calc
      _ = 122 * c * d + 122 * d := by ring
      _ = _ := by rw [← hEq]; ac_rfl
  have hRem : (11 : ℕ) ^ 777 ∣ 122 * d + 1 := by
    apply (Nat.dvd_add_right hPower).mp
    rw [← hSum]
    exact dvd_mul_of_dvd_right hDvd (122 * d)
  have hSmall : 122 * d + 1 < (11 : ℕ) ^ 777 :=
    (Nat.succ_le_succ (Nat.mul_le_mul_left 122 hd)).trans_lt (by decide +kernel)
  exact hSmall.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hRem)

set_option exponentiation.threshold 11146 in
/-- The two valuation bounds make the successor larger than the binary
half-exponent cutoff and the full eleven seed. -/
theorem successor_exceeds_seed_of_weights {m e r : ℕ}
    (hm : 14200 ≤ m) (he : 838 ≤ e)
    (h2 : m - 3054 ≤ padicValNat 2 (r + 1))
    (h11 : e - 3211 ≤ padicValNat 11 (r + 1)) :
    2 ^ (m / 2 + 1) < r + 1 ∧ 1 + 11 ^ e < r + 1 := by
  have hTwoDvd : (2 : ℕ) ^ (m - 3054) ∣ r + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1) (Nat.succ_ne_zero r)).2 h2
  have hElevenDvd : (11 : ℕ) ^ (e - 3211) ∣ r + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero r)).2 h11
  have hJoint : (2 : ℕ) ^ (m - 3054) * 11 ^ (e - 3211) ≤ r + 1 :=
    Nat.le_of_dvd (Nat.succ_pos r)
      (((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd hTwoDvd hElevenDvd)
  have hBinary : (2 : ℕ) ^ (m / 2 + 1) < r + 1 :=
    (Nat.pow_lt_pow_right (by decide) (by omega)).trans_le
      (Nat.le_of_dvd (Nat.succ_pos r) hTwoDvd)
  have hEleven : 1 + (11 : ℕ) ^ e < r + 1 := calc
    _ ≤ (11 : ℕ) ^ (e + 1) := by
      have hLe := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ))
        (show 1 ≤ e by omega)
      rw [pow_one] at hLe
      rw [pow_succ]
      omega
    _ ≤ 11 ^ (3212 + (e - 3211)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 11 ^ 3212 * 11 ^ (e - 3211) := pow_add _ _ _
    _ < 2 ^ 11146 * 11 ^ (e - 3211) :=
      Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.pow_pos (by decide))
    _ ≤ 2 ^ (m - 3054) * 11 ^ (e - 3211) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ r + 1 := hJoint
  exact ⟨hBinary, hEleven⟩

end OMA.Erdos1052Z11LargePrimePairSuccessor
