import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryFactor1514

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

-- Lucas data from @adammcarter's accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.

private theorem prime_94743137 : Nat.Prime 94743137 := by
  refine prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 2, 929, 3187] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A factor of the binary term at exponent 1514 whose successor is divisible by 32507. -/
def binaryFactor1514 : ℕ := 83940354459118810481

theorem binary_factor_1514_prime : binaryFactor1514.Prime := by
  refine prime_of_lucas_list (a := 3) (fuel := 67) (by decide +kernel)
    [2, 2, 2, 2, 5, 757, 1193, 12263, 94743137] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_94743137
    | norm_num

theorem binary_factor_1514_dvd : binaryFactor1514 ∣ 2 ^ (1514 : ℕ) + 1 := by
  decide +kernel

theorem binary_factor_1514_successor : 32507 ∣ binaryFactor1514 + 1 := by
  decide +kernel

#print axioms binary_factor_1514_prime
#print axioms binary_factor_1514_dvd
#print axioms binary_factor_1514_successor

end OMA.Erdos1052Z11BinaryFactor1514
