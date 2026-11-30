import Erdos1052Z11BinarySeedQuotientChain
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinarySquareBlock

open private seedAt seed_quotient_step from Erdos1052Z11BinarySeedQuotientChain
set_option exponentiation.threshold 1500

/-- Multiplying the odd half-index by itself supplies a third binary block. -/
theorem near_binary_square_third_block {p : ℕ} (hpOdd : Odd p) (hpLo : 2503 ≤ p) :
    ∃ d : ℕ, (2 : ℕ) ^ (2 * p ^ 2) + 1 = (2 ^ (2 * p) + 1) * d ∧ 10 ^ 900 < d := by
  have hpPos : 0 < p := (by decide : 0 < 2503).trans_le hpLo
  obtain ⟨d, hLarge, hFactor⟩ := seed_quotient_step hpPos hpOdd hpLo
  have hFloor : (10 : ℕ) ^ 900 ≤ ((10 : ℕ) ^ 107) ^ 14 := calc
    _ ≤ (10 : ℕ) ^ (107 * 14) := Nat.pow_le_pow_right (by decide) (by decide)
    _ = _ := pow_mul _ _ _
  exact ⟨d, by simpa only [seedAt, pow_two] using hFactor, hFloor.trans_lt hLarge⟩

#print axioms near_binary_square_third_block

end OMA.Erdos1052Z11NearBinarySquareBlock
