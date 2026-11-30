import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryFactor1814

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

-- Lucas data from @adammcarter's accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.

/-- A factor of the binary term at exponent 1814 whose successor is divisible by 25. -/
def binaryFactor1814 : ℕ := 36684968468392674349

theorem binary_factor_1814_prime : binaryFactor1814.Prime := by
  refine prime_of_lucas_list (a := 6) (fuel := 65) (by decide +kernel)
    [2, 2, 3, 907, 5981, 298937, 1885151] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem binary_factor_1814_dvd : binaryFactor1814 ∣ 2 ^ (1814 : ℕ) + 1 := by
  decide +kernel

theorem binary_factor_1814_successor : 25 ∣ binaryFactor1814 + 1 := by
  decide +kernel

#print axioms binary_factor_1814_prime
#print axioms binary_factor_1814_dvd
#print axioms binary_factor_1814_successor

end OMA.Erdos1052Z11BinaryFactor1814
