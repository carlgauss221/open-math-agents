import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.GeomSum

namespace OMA.Erdos1052Z11ElevenSquareSeedBlocks

/-- A square odd half-index yields two quotient factors above the given bound. -/
theorem eleven_square_seed_blocks {p M : ℕ} (hpOdd : Odd p) (hpLo : 3 ≤ p)
    (hM : M * 122 < 11 ^ (2 * p)) :
    ∃ A B : ℕ, (1 + 11 ^ (2 * p ^ 2)) / 122 = A * B ∧ M < A ∧ M < B := by
  let S : ℕ := 1 + 11 ^ (2 * p)
  let H : ℕ := 1 + 11 ^ (2 * p ^ 2)
  have h122 : 122 ∣ S := by
    change 1 + 11 ^ 2 ∣ 1 + 11 ^ (2 * p)
    rw [pow_mul 11 2 p]
    simpa only [one_pow] using hpOdd.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ 2)
  have hSH : S ∣ H := by
    change 1 + 11 ^ (2 * p) ∣ 1 + 11 ^ (2 * p ^ 2)
    rw [pow_two p, ← Nat.mul_assoc, pow_mul 11 (2 * p) p]
    simpa only [one_pow] using hpOdd.nat_add_dvd_pow_add_pow 1 ((11 : ℕ) ^ (2 * p))
  let A := S / 122
  let B := H / S
  have hSFactor : S = 122 * A := (Nat.mul_div_cancel' h122).symm
  have hHFactor : H = S * B := (Nat.mul_div_cancel' hSH).symm
  refine ⟨A, B, ?_, ?_, ?_⟩
  · change H / 122 = A * B
    rw [hHFactor, hSFactor, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ (by decide)
  · apply (Nat.lt_div_iff_mul_lt_of_dvd (by decide : (122 : ℕ) ≠ 0) h122).mpr
    exact hM.trans (Nat.lt_add_of_pos_left (by decide))
  · have hSPos : 0 < S := Nat.add_pos_left (by decide) _
    have hSUpper : S ≤ (11 : ℕ) ^ (2 * p + 1) := by
      have hPos := Nat.pow_pos (n := 2 * p) (by decide : 0 < (11 : ℕ))
      dsimp only [S]
      rw [pow_succ]
      omega
    have hGap : 2 * p + (2 * p + 1) ≤ 2 * p ^ 2 := by
      have hMul := Nat.mul_le_mul_left p hpLo
      rw [pow_two]
      omega
    have hB : (11 : ℕ) ^ (2 * p) < B := by
      apply (Nat.lt_div_iff_mul_lt_of_dvd hSPos.ne' hSH).mpr
      calc
        _ ≤ (11 : ℕ) ^ (2 * p) * 11 ^ (2 * p + 1) := Nat.mul_le_mul_left _ hSUpper
        _ = (11 : ℕ) ^ (2 * p + (2 * p + 1)) := (pow_add _ _ _).symm
        _ ≤ (11 : ℕ) ^ (2 * p ^ 2) := Nat.pow_le_pow_right (by decide) hGap
        _ < H := Nat.lt_add_of_pos_left (by decide)
    exact ((Nat.le_mul_of_pos_right M (by decide : 0 < (122 : ℕ))).trans_lt hM).trans hB

end OMA.Erdos1052Z11ElevenSquareSeedBlocks
