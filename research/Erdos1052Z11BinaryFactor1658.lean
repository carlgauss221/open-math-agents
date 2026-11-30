import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryFactor1658

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

-- Lucas data from @adammcarter's accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.

private theorem prime_2489535877 : Nat.Prime 2489535877 := by
  refine prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 3, 19, 10919017] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A factor of the binary term at exponent 1658 whose successor is divisible by 32939. -/
def binaryFactor1658 : ℕ := 464235512584146182617

theorem binary_factor_1658_prime : binaryFactor1658.Prime := by
  refine prime_of_lucas_list (a := 5) (fuel := 69) (by decide +kernel)
    [2, 2, 2, 3, 11, 127, 829, 6709, 2489535877] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_2489535877
    | norm_num

theorem binary_factor_1658_dvd : binaryFactor1658 ∣ 2 ^ (1658 : ℕ) + 1 := by
  decide +kernel

theorem binary_factor_1658_successor : 32939 ∣ binaryFactor1658 + 1 := by
  decide +kernel

#print axioms binary_factor_1658_prime
#print axioms binary_factor_1658_dvd
#print axioms binary_factor_1658_successor

end OMA.Erdos1052Z11BinaryFactor1658
