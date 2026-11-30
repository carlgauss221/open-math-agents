import Erdos1052Z11BinaryFactor1658
import Erdos1052Z11BinaryIndexSecondSuccessor

namespace OMA.Erdos1052Z11BinaryIndex829

open OMA.Erdos1052Z11BinaryIndexSecondSuccessor (binary_not_dvd_of_squared_second_successor)
open OMA.Erdos1052Z11BinaryFactor1658
  (binaryFactor1658 binary_factor_1658_prime binary_factor_1658_dvd binary_factor_1658_successor)

set_option exponentiation.threshold 2048

/-- A binary seed prime at index 829 would supply 32939, whose successor repeats 3. -/
theorem binary_not_dvd_829 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) :
    ¬ 829 ∣ padicValNat 2 n :=
  binary_not_dvd_of_squared_second_successor h hS hm4
    (by decide : Odd 829) binary_factor_1658_prime
    (by decide +kernel : binaryFactor1658 ≠ 2) (by decide +kernel : binaryFactor1658 ≠ 11)
    binary_factor_1658_dvd (by norm_num : Nat.Prime 32939) (by decide) (by decide)
    binary_factor_1658_successor (by decide : Nat.Prime 3) (by decide) (by decide) (by decide)

end OMA.Erdos1052Z11BinaryIndex829
