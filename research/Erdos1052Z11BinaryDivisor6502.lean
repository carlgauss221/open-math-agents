import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11BinaryDivisor6502

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 7000

/-- An explicit divisor of the normalized binary seed below the exterior-prime bound. -/
theorem binary_seed_divisor_at_6502 :
    1 < (4283689119129244189 : ℕ) ∧
      (4283689119129244189 : ℕ) < 25364273089539473407 ∧
      4283689119129244189 ∣ ((2 : ℕ) ^ 6502 + 1) / 5 := by
  decide +kernel

/-- The normalized binary seed at 6502 violates the common exterior-prime bound. -/
theorem core45_binary_exponent_ne_6502 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n ≠ 6502 := by
  intro hm
  obtain ⟨hd, hdHi, hDvd⟩ := binary_seed_divisor_at_6502
  have hForbidden :=
    (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hdHi).1
  rw [hm] at hForbidden
  exact hForbidden hDvd

#print axioms binary_seed_divisor_at_6502
#print axioms core45_binary_exponent_ne_6502

end OMA.Erdos1052Z11BinaryDivisor6502
