import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option exponentiation.threshold 5300

-- The candidate divisors are from FactorDB. Lean checks the divisions.

/-- A nontrivial divisor of the normalized eleven seed is below the
common exterior floor at half-index 503. -/
theorem core45_eleven_half_ne_503 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 503 := by
  intro ht
  have he : n.factorization 11 = 1006 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 48811575986839417)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hNo
  exact hNo (by decide +kernel)

/-- The normalized binary seed at half-index 2591 also has a divisor below
the common exterior floor. -/
theorem core45_binary_half_ne_2591 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    padicValNat 2 n / 2 ≠ 2591 := by
  intro hs
  have hm : padicValNat 2 n = 5182 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 140594438891359129)
    h hS hm4 he4 hb hCore (by decide) (by decide)).1
  rw [hm] at hNo
  exact hNo (by decide +kernel)

#print axioms core45_eleven_half_ne_503
#print axioms core45_binary_half_ne_2591

end OMA.Erdos1052Z11SmallSeedDivisorsAt503And2591
