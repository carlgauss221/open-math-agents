import Erdos1052Z11BinaryDivisorRows8306To8678
import Erdos1052Z11Core45NoSmallSeedDivisor

/-! Three binary exponents excluded by the common exterior floor. -/

namespace OMA.Erdos1052Z11BinaryDivisors8306To8678

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinaryDivisorRows8306To8678
  (binary_seed_small_divisor_at_8306 binary_seed_small_divisor_at_8486 binary_seed_small_divisor_at_8678)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option exponentiation.threshold 8700

/-- The three normalized seeds have divisors below the common exterior floor. -/
theorem core45_binary_exponent_not_8306_8486_8678 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n ≠ 8306 ∧ padicValNat 2 n ≠ 8486 ∧ padicValNat 2 n ≠ 8678 := by
  have exclude {m : ℕ}
      (hDivisor : ∃ d : ℕ, 1 < d ∧ d < 25364273089539473407 ∧ d ∣ (2 ^ m + 1) / 5) :
      padicValNat 2 n ≠ m := by
    intro hm
    obtain ⟨d, hd, hdHi, hDvd⟩ := hDivisor
    have hForbidden := (core45_no_small_normalized_seed_divisor h hS hm4 he4 hb hCore hd hdHi).1
    rw [hm] at hForbidden
    exact hForbidden hDvd
  exact ⟨exclude binary_seed_small_divisor_at_8306, exclude binary_seed_small_divisor_at_8486,
    exclude binary_seed_small_divisor_at_8678⟩

#print axioms core45_binary_exponent_not_8306_8486_8678

end OMA.Erdos1052Z11BinaryDivisors8306To8678
