import Mathlib.Data.Nat.Basic

/-! A small divisor of the normalized binary seed at exponent 8038. -/

namespace OMA.Erdos1052Z11BinaryDivisorRow8038

set_option exponentiation.threshold 8100

theorem binary_seed_small_divisor_at_8038 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 8038 + 1) / 5 := by
  refine ⟨1006649106109, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms binary_seed_small_divisor_at_8038

end OMA.Erdos1052Z11BinaryDivisorRow8038
