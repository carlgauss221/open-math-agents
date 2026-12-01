import Erdos1052Z11Core45NoSmallSeedDivisor

namespace OMA.Erdos1052Z11SmallElevenDivisorsThrough1726

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45NoSmallSeedDivisor (core45_no_small_normalized_seed_divisor)

set_option exponentiation.threshold 1800

-- The candidate divisors are from FactorDB. Lean checks the divisions.

/-- The normalized eleven seed at half-index 811 has a nontrivial
divisor below the common exterior floor. -/
theorem core45_eleven_half_ne_811 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 811 := by
  intro ht
  have he : n.factorization 11 = 1622 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 15834834077266290601)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hNo
  exact hNo (by decide +kernel)

/-- The normalized eleven seed at half-index 839 has a nontrivial
divisor below the common exterior floor. -/
theorem core45_eleven_half_ne_839 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 839 := by
  intro ht
  have he : n.factorization 11 = 1678 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 2135942234969)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hNo
  exact hNo (by decide +kernel)

/-- The normalized eleven seed at half-index 863 has a nontrivial
divisor below the common exterior floor. -/
theorem core45_eleven_half_ne_863 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    n.factorization 11 / 2 ≠ 863 := by
  intro ht
  have he : n.factorization 11 = 1726 := by omega
  have hNo := (core45_no_small_normalized_seed_divisor (d := 242163989601697)
    h hS hm4 he4 hb hCore (by decide) (by decide)).2
  rw [he] at hNo
  exact hNo (by decide +kernel)

#print axioms core45_eleven_half_ne_811
#print axioms core45_eleven_half_ne_839
#print axioms core45_eleven_half_ne_863

end OMA.Erdos1052Z11SmallElevenDivisorsThrough1726
