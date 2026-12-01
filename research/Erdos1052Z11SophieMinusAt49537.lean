import Erdos1052Z11NestedSophieDivisibility
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieMinusAt49537

open OMA.Erdos1052Z11NestedSophieDivisibility (sophieMinus)
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option exponentiation.threshold 100000

theorem small_divisor_67370321_prime : Nat.Prime 67370321 := by
  refine prime_of_lucas_list (a := 3) (fuel := 27) (by decide +kernel)
    [2, 2, 2, 2, 5, 17, 49537] (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem sophie_minus_proper_divisor_at_49537 :
    (67370321 : ℕ) ∣ sophieMinus 49537 ∧ 1 < (67370321 : ℕ) ∧
      67370321 < sophieMinus 49537 := by
  decide +kernel

theorem sophie_minus_not_prime_at_49537 : ¬ (sophieMinus 49537).Prime := by
  intro hPrime
  obtain ⟨hDvd, hOne, hLt⟩ := sophie_minus_proper_divisor_at_49537
  exact ((Nat.dvd_prime hPrime).mp hDvd).elim hOne.ne' hLt.ne

theorem small_divisor_dvd_normalized_binary_99074 :
    (67370321 : ℕ) ∣ ((2 : ℕ) ^ 99074 + 1) / 5 := by
  decide +kernel

#print axioms small_divisor_67370321_prime
#print axioms small_divisor_dvd_normalized_binary_99074
#print axioms sophie_minus_proper_divisor_at_49537
#print axioms sophie_minus_not_prime_at_49537

end OMA.Erdos1052Z11SophieMinusAt49537
