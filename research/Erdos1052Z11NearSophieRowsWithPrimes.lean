import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearSophieWitnessPrimes

namespace OMA.Erdos1052Z11NearSophieRowsWithPrimes

open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieSuccessorArithmeticCheck sophieSuccessorRowCheck sophie_successor_checked_of_arithmetic)
open OMA.Erdos1052Z11NearSophieWitnessPrimes
  (sophieWitnessPrimes prime_of_mem_sophie_witness_primes)

/-- Reuse one primality certificate for each distinct successor divisor. -/
theorem near_sophie_rows_checked {xs : List (ℕ × Bool × ℕ)}
    (hArithmetic : xs.all (fun row => sophieSuccessorArithmeticCheck row.1 row.2.1 row.2.2) = true)
    (hPrimes : xs.all (fun row => sophieWitnessPrimes.contains row.2.2) = true) :
    xs.all (fun row => sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true := by
  apply List.all_eq_true.mpr
  intro row hMem
  exact sophie_successor_checked_of_arithmetic (List.all_eq_true.mp hArithmetic row hMem)
    (prime_of_mem_sophie_witness_primes (List.contains_iff_mem.mp (List.all_eq_true.mp hPrimes row hMem)))

end OMA.Erdos1052Z11NearSophieRowsWithPrimes
