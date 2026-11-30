import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11LargeBinaryBlockExclusion

/-- Two large coprime divisors of a binary seed rule out any prime at the complementary size. -/
theorem binary_seed_too_small_of_large_coprime_blocks {m g A B s : ℕ}
    (hmg : g ≤ m) (hm : 0 < m) (hAB : A.Coprime B)
    (hABDiv : A * B ∣ 2 ^ m + 1) (hA : 2 ^ (g + 1) ≤ A) (hB : 2 ^ (g + 1) ≤ B)
    (hs : s.Prime) (hsBig : 2 ^ (m - g) ≤ s) :
    ¬ s ∣ 2 ^ m + 1 := by
  intro hsDvd
  have hSeedLt : (2 : ℕ) ^ m + 1 < 2 ^ (m + 1) := by
    have hPow : 1 < (2 : ℕ) ^ m := by
      simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hm
    rw [pow_succ]
    omega
  have hPair (d : ℕ) (hd : ¬ s ∣ d) (hdDvd : d ∣ 2 ^ m + 1) (hdBig : 2 ^ (g + 1) ≤ d) :
      False := by
    have hCoprime := hs.coprime_iff_not_dvd.mpr hd
    have hDvd := hCoprime.mul_dvd_of_dvd_of_dvd hsDvd hdDvd
    have hLow : (2 : ℕ) ^ (m + 1) ≤ s * d := calc
      _ = 2 ^ (m - g) * 2 ^ (g + 1) := by
        rw [← pow_add, show m - g + (g + 1) = m + 1 by omega]
      _ ≤ s * d := Nat.mul_le_mul hsBig hdBig
    exact (hSeedLt.trans_le hLow).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hDvd)
  by_cases hsA : s ∣ A
  · have hsB : ¬ s ∣ B := fun hsB => hs.not_dvd_one (hAB.gcd_eq_one ▸ Nat.dvd_gcd hsA hsB)
    exact hPair B hsB ((dvd_mul_left B A).trans hABDiv) hB
  · exact hPair A hsA ((dvd_mul_right A B).trans hABDiv) hA

end OMA.Erdos1052Z11LargeBinaryBlockExclusion
