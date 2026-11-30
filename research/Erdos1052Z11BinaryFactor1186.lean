import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryFactor1186

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

-- Lucas data from @adammcarter's accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.

private theorem prime_33714884229217 : Nat.Prime 33714884229217 := by
  refine prime_of_lucas_list (a := 5) (fuel := 45) (by decide +kernel)
    [2, 2, 2, 2, 2, 3, 523, 15091, 44497] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_6773252811881236867 : Nat.Prime 6773252811881236867 := by
  refine prime_of_lucas_list (a := 2) (fuel := 63) (by decide +kernel)
    [2, 3, 3, 11161, 33714884229217] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_33714884229217 | norm_num

/-- A factor of the binary term at exponent 1186 whose successor is divisible by nine. -/
def binaryFactor1186 : ℕ := 23360190343863455255753897

theorem binary_factor_1186_prime : binaryFactor1186.Prime := by
  refine prime_of_lucas_list (a := 3) (fuel := 85) (by decide +kernel)
    [2, 2, 2, 593, 727, 6773252811881236867] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact prime_6773252811881236867
    | norm_num

theorem binary_factor_1186_dvd : binaryFactor1186 ∣ 2 ^ (1186 : ℕ) + 1 := by
  decide +kernel

theorem binary_factor_1186_successor : 9 ∣ binaryFactor1186 + 1 := by
  decide +kernel

#print axioms binary_factor_1186_prime
#print axioms binary_factor_1186_dvd
#print axioms binary_factor_1186_successor

end OMA.Erdos1052Z11BinaryFactor1186
