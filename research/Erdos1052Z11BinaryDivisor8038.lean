import Erdos1052Z11BinaryDivisorRow8038
import Erdos1052Z11Core45NoSmallSeedDivisor

/-! Exclusion of binary exponent 8038 in both 45-prime cores. -/

namespace OMA.Erdos1052Z11BinaryDivisor8038

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryDivisorRow8038 (binary_seed_small_divisor_at_8038)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option exponentiation.threshold 8100

/-- The normalized binary seed at 8038 has a divisor below the common exterior floor. -/
theorem core45_binary_exponent_ne_8038 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n ≠ 8038 := by
  intro hm
  obtain ⟨d, hd, hdHi, hDvd⟩ := binary_seed_small_divisor_at_8038
  have hForbidden := (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hdHi).1
  rw [hm] at hForbidden
  exact hForbidden hDvd

#print axioms core45_binary_exponent_ne_8038

end OMA.Erdos1052Z11BinaryDivisor8038
