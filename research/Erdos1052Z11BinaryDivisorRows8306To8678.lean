import Mathlib.Data.Nat.Basic

/-! Small divisors of three normalized binary seeds. -/

namespace OMA.Erdos1052Z11BinaryDivisorRows8306To8678

set_option exponentiation.threshold 8700

theorem binary_seed_small_divisor_at_8306 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 8306 + 1) / 5 := by
  refine ⟨686388140561423737, ?_, ?_, ?_⟩ <;> decide +kernel

theorem binary_seed_small_divisor_at_8486 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 8486 + 1) / 5 := by
  refine ⟨7409855012495427781, ?_, ?_, ?_⟩ <;> decide +kernel

theorem binary_seed_small_divisor_at_8678 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 8678 + 1) / 5 := by
  refine ⟨27423363107993, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms binary_seed_small_divisor_at_8306
#print axioms binary_seed_small_divisor_at_8486
#print axioms binary_seed_small_divisor_at_8678

end OMA.Erdos1052Z11BinaryDivisorRows8306To8678
