import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11BinarySeedTooSmall

/-- Two distinct large prime divisors rule out any prime at the complementary size. -/
theorem binary_seed_too_small {m g a b s : ℕ}
    (hmg : g ≤ m) (hm : 0 < m) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (haDvd : a ∣ 2 ^ m + 1) (hbDvd : b ∣ 2 ^ m + 1)
    (haBig : 2 ^ (g + 1) ≤ a) (hbBig : 2 ^ (g + 1) ≤ b)
    (hs : s.Prime) (hsBig : 2 ^ (m - g) ≤ s) :
    ¬ s ∣ 2 ^ m + 1 := by
  intro hsDvd
  have hSeedLt : (2 : ℕ) ^ m + 1 < 2 ^ (m + 1) := by
    have hPow : 1 < (2 : ℕ) ^ m := by
      simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hm
    rw [pow_succ]
    omega
  have hPair (t : ℕ) (ht : t.Prime) (hst : s ≠ t)
      (htDvd : t ∣ 2 ^ m + 1) (htBig : 2 ^ (g + 1) ≤ t) : False := by
    have hDvd := Nat.Prime.dvd_mul_of_dvd_ne hst hs ht hsDvd htDvd
    have hLow : (2 : ℕ) ^ (m + 1) ≤ s * t := calc
      _ = 2 ^ (m - g) * 2 ^ (g + 1) := by
        rw [← pow_add, show m - g + (g + 1) = m + 1 by omega]
      _ ≤ s * t := Nat.mul_le_mul hsBig htBig
    exact (hSeedLt.trans_le hLow).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hDvd)
  by_cases hsa : s = a
  · exact hPair b hb (fun hsb => hab (hsa.symm.trans hsb)) hbDvd hbBig
  · exact hPair a ha hsa haDvd haBig

/-- The even exponent expresses the seed as a power of `11 ^ 2`. -/
theorem eleven_quotient_succ_le_pow {e : ℕ} (hePos : 0 < e) (heEven : e % 2 = 0) :
    (1 + 11 ^ e) / 122 + 1 ≤ 2 ^ (7 * (e / 2)) := by
  have hPow : 1 < (11 : ℕ) ^ e := by
    simpa using Nat.pow_lt_pow_right (by decide : 1 < (11 : ℕ)) hePos
  have hDiv : (1 + 11 ^ e) / 122 < (11 : ℕ) ^ e :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (122 : ℕ))).mpr (by omega)
  calc
    _ ≤ 11 ^ e := Nat.succ_le_of_lt hDiv
    _ = ((11 : ℕ) ^ 2) ^ (e / 2) := by
      rw [← pow_mul, show 2 * (e / 2) = e by omega]
    _ ≤ ((2 : ℕ) ^ 7) ^ (e / 2) := Nat.pow_le_pow_left (by decide) _
    _ = _ := (pow_mul _ _ _).symm

end OMA.Erdos1052Z11BinarySeedTooSmall
