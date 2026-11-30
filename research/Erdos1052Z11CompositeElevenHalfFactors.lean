import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11CompositeElevenHalfFactors

/-- A composite half-index produces two large factors of the reduced eleven seed. -/
theorem composite_eleven_half_seed_factors {e : ℕ}
    (he382 : 382 ≤ e) (he4 : e % 4 = 2)
    (hLow : ∀ p, p.Prime → p ∣ e / 2 → 191 ≤ p)
    (hNonprime : ¬ (e / 2).Prime) :
    ∃ A B : ℕ, (1 + 11 ^ e) / 122 = A * B ∧ 10 ^ 264 < A ∧ 10 ^ 264 < B := by
  obtain ⟨p, hp, hpDvd⟩ := Nat.exists_prime_and_dvd (show e / 2 ≠ 1 by omega)
  have hpLow := hLow p hp hpDvd
  obtain ⟨k, hHalf⟩ := hpDvd
  have hKLow : 2 ≤ k := by
    by_contra! hLt
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero] at hHalf
      omega
    · apply hNonprime
      rwa [hHalf, Nat.mul_one]
  have hOdd : Odd (p * k) := hHalf ▸ Nat.odd_iff.mpr (show e / 2 % 2 = 1 by omega)
  obtain ⟨hpOdd, hkOdd⟩ := Nat.odd_mul.mp hOdd
  have hIndex : e = (2 * p) * k := by
    rw [Nat.mul_assoc, ← hHalf]
    omega
  let S : ℕ := 1 + 11 ^ (2 * p)
  let H : ℕ := 1 + 11 ^ e
  have hSmallDvd : 122 ∣ S := by
    change 1 + 11 ^ 2 ∣ 1 + 11 ^ (2 * p)
    rw [pow_mul]
    simpa only [one_pow] using hpOdd.nat_add_dvd_pow_add_pow 1 (11 ^ 2)
  have hSeedDvd : S ∣ H := by
    change 1 + 11 ^ (2 * p) ∣ 1 + 11 ^ e
    rw [hIndex, pow_mul 11 (2 * p) k]
    simpa only [one_pow] using hkOdd.nat_add_dvd_pow_add_pow 1 (11 ^ (2 * p))
  let A := S / 122
  let B := H / S
  have hSFactor : S = 122 * A := (Nat.mul_div_cancel' hSmallDvd).symm
  have hHFactor : H = S * B := (Nat.mul_div_cancel' hSeedDvd).symm
  refine ⟨A, B, ?_, ?_, ?_⟩
  · change H / 122 = A * B
    rw [hHFactor, hSFactor, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (by decide)
  · change (10 : ℕ) ^ 264 < S / 122
    apply (Nat.lt_div_iff_mul_lt_of_dvd (by decide : (122 : ℕ) ≠ 0) hSmallDvd).mpr
    calc
      _ < (11 : ℕ) ^ 382 := by decide +kernel
      _ ≤ 11 ^ (2 * p) := Nat.pow_le_pow_right (by decide) (by omega)
      _ < S := Nat.lt_add_of_pos_left (by decide)
  · change (10 : ℕ) ^ 264 < H / S
    have hSPos : 0 < S := Nat.add_pos_left (by decide) _
    have hSLe : S ≤ (11 : ℕ) ^ (2 * p + 1) := by
      have hPow := Nat.pow_pos (n := 2 * p) (by decide : 0 < (11 : ℕ))
      dsimp [S]
      rw [pow_succ]
      omega
    have hGap : 381 + (2 * p + 1) ≤ e := by
      have hMul := Nat.mul_le_mul_left (2 * p) hKLow
      omega
    apply (Nat.lt_div_iff_mul_lt_of_dvd hSPos.ne' hSeedDvd).mpr
    calc
      _ ≤ (11 : ℕ) ^ 381 * 11 ^ (2 * p + 1) := Nat.mul_le_mul (by decide +kernel) hSLe
      _ = 11 ^ (381 + (2 * p + 1)) := (pow_add _ _ _).symm
      _ ≤ 11 ^ e := Nat.pow_le_pow_right (by decide) hGap
      _ < H := Nat.lt_add_of_pos_left (by decide)

end OMA.Erdos1052Z11CompositeElevenHalfFactors
