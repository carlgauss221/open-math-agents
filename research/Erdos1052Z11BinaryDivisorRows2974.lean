import Mathlib.Data.Nat.Basic

/-! Divisors of the normalized binary seed in the six cases to exclude. -/

namespace OMA.Erdos1052Z11BinaryDivisorRows2974

set_option exponentiation.threshold 6500

theorem binary_seed_small_divisor_at_5794 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 5794 + 1) / 5 := by
  refine ⟨1814386872997138213, ?_, ?_, ?_⟩ <;> decide +kernel

theorem binary_seed_small_divisor_at_5942 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 5942 + 1) / 5 := by
  refine ⟨309222504868441, ?_, ?_, ?_⟩ <;> decide +kernel

theorem binary_seed_small_divisor_at_6022 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 6022 + 1) / 5 := by
  refine ⟨1838247862229, ?_, ?_, ?_⟩ <;> decide +kernel

theorem binary_seed_wrong_residue_at_6082 :
    (27355152184604175317 : ℕ) ∣ (2 ^ 6082 + 1) / 5 ∧
      (27355152184604175317 : ℕ) % 3 = 2 := by
  decide +kernel

theorem binary_seed_small_divisor_at_6166 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 6166 + 1) / 5 := by
  refine ⟨39825936273533, ?_, ?_, ?_⟩ <;> decide +kernel

theorem binary_seed_small_divisor_at_6434 :
    ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ 6434 + 1) / 5 := by
  refine ⟨4163542550985749, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms binary_seed_small_divisor_at_5794
#print axioms binary_seed_small_divisor_at_5942
#print axioms binary_seed_small_divisor_at_6022
#print axioms binary_seed_wrong_residue_at_6082
#print axioms binary_seed_small_divisor_at_6166
#print axioms binary_seed_small_divisor_at_6434

end OMA.Erdos1052Z11BinaryDivisorRows2974
