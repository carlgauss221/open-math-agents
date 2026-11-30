import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinaryFactor566

open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

-- Lucas data from @adammcarter's accepted reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.

private theorem prime_47392381 : Nat.Prime 47392381 := by
  refine prime_of_lucas_list (a := 6) (fuel := 26) (by decide +kernel)
    [2, 2, 3, 3, 5, 7, 29, 1297] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_35273039401 : Nat.Prime 35273039401 := by
  refine prime_of_lucas_list (a := 7) (fuel := 36) (by decide +kernel)
    [2, 2, 2, 3, 3, 5, 5, 47, 293, 1423] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_111349165273 : Nat.Prime 111349165273 := by
  refine prime_of_lucas_list (a := 5) (fuel := 37) (by decide +kernel)
    [2, 2, 2, 3, 47, 61, 331, 4889] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine prime_of_lucas_list (a := 3) (fuel := 38) (by decide +kernel)
    [2, 2, 2, 2, 5, 47, 2887, 15271] (by decide +kernel) ?_ (by decide +kernel)
    (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A factor of the binary term at exponent 566 whose successor is divisible by 449. -/
def binaryFactor566 : ℕ :=
  3108270227561166513471139050917630250627849827446163307471742778796333223910258298061

private def predecessorFactors : List ℕ :=
  [2, 2, 3, 3, 3, 5, 11, 29, 31, 41, 43, 71, 113, 127, 281, 283,
   86171, 122921, 1681003, 7416361, 47392381, 35273039401, 111349165273, 165768537521]

theorem binary_factor_566_prime : binaryFactor566.Prime := by
  refine prime_of_lucas_list (a := 7) (fuel := 281) (by decide +kernel)
    predecessorFactors (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [predecessorFactors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact prime_47392381
    | exact prime_35273039401
    | exact prime_111349165273
    | exact prime_165768537521
    | norm_num

theorem binary_factor_566_dvd : binaryFactor566 ∣ 2 ^ (566 : ℕ) + 1 := by
  decide +kernel

theorem binary_factor_566_successor : 449 ∣ binaryFactor566 + 1 := by
  decide +kernel

#print axioms binary_factor_566_prime
#print axioms binary_factor_566_dvd
#print axioms binary_factor_566_successor

end OMA.Erdos1052Z11BinaryFactor566
