import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryFactor1306

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

-- Lucas data from @adammcarter's accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.

private theorem prime_302326397 : Nat.Prime 302326397 := by
  refine prime_of_lucas_list (a := 2) (fuel := 29) (by decide +kernel)
    [2, 2, 239, 316241] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_437768622857 : Nat.Prime 437768622857 := by
  refine prime_of_lucas_list (a := 3) (fuel := 39) (by decide +kernel)
    [2, 2, 2, 181, 302326397] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_302326397 | norm_num

/-- A factor of the binary term at exponent 1306 whose successor is divisible by 233. -/
def binaryFactor1306 : ℕ := 26214220912037007616369852597

theorem binary_factor_1306_prime : binaryFactor1306.Prime := by
  refine prime_of_lucas_list (a := 5) (fuel := 95) (by decide +kernel)
    [2, 2, 3, 41, 653, 162251, 1148753, 437768622857] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_437768622857
    | norm_num

theorem binary_factor_1306_dvd : binaryFactor1306 ∣ 2 ^ (1306 : ℕ) + 1 := by
  decide +kernel

theorem binary_factor_1306_successor : 233 ∣ binaryFactor1306 + 1 := by
  decide +kernel

#print axioms binary_factor_1306_prime
#print axioms binary_factor_1306_dvd
#print axioms binary_factor_1306_successor

end OMA.Erdos1052Z11BinaryFactor1306
