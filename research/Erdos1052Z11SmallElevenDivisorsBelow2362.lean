import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11SmallElevenDivisorsBelow2362

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option exponentiation.threshold 2400

-- The candidate divisors are from FactorDB. Lean checks the divisions.

/-- The normalized eleven seed at half-index 1061 has a nontrivial
divisor below the common exterior floor. -/
theorem core45_eleven_half_ne_1061 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 1061 := by
  intro ht
  have he : n.factorization 11 = 2122 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 5866332730802653)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hNo
  exact hNo (by decide +kernel)

/-- The normalized eleven seed at half-index 1097 has a nontrivial
divisor below the common exterior floor. -/
theorem core45_eleven_half_ne_1097 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 1097 := by
  intro ht
  have he : n.factorization 11 = 2194 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 875601332753586493)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hNo
  exact hNo (by decide +kernel)

#print axioms core45_eleven_half_ne_1061
#print axioms core45_eleven_half_ne_1097

end OMA.Erdos1052Z11SmallElevenDivisorsBelow2362
