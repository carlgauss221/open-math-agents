import Erdos1052PrimeIndexCertificates
import Erdos1052Z11NestedSophieDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSophieGoldilocks

open private prime_of_proth_certificate squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus)

def goldilocks : ℕ := 18446744069414584321

/-- Proth certificate for the prime dividing the minus-block successor. -/
theorem goldilocks_prime : goldilocks.Prime := by
  apply prime_of_proth_certificate (a := 7) (n := 31) (k := 4294967295)
  · decide
  · decide
  · decide
  have hc := squarePower_modEq goldilocks 7 64 (4294967295 * 2 ^ 31) (by decide)
  have hVal : squarePower goldilocks 7 64 (4294967295 * 2 ^ 31) = goldilocks - 1 := by
    decide +kernel
  rw [hVal] at hc
  exact hc.symm

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 20000 in
theorem goldilocks_dvd_minus_16193_successor : goldilocks ∣ sophieMinus 16193 + 1 := by
  decide +kernel

#print axioms goldilocks_prime
#print axioms goldilocks_dvd_minus_16193_successor

end OMA.Erdos1052Z11NearSophieGoldilocks
