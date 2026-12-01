import Erdos1052Z11NearElevenSuccessorRows
import Erdos1052Z11NearElevenSuccessorPrimes

namespace OMA.Erdos1052Z11NearElevenRowsWithPrimes

open OMA.Erdos1052Z11NearElevenSuccessorRows (elevenSuccessorRowCheck)
open OMA.Erdos1052Z11NearElevenSuccessorPrimes
  (elevenSuccessorPrimes prime_of_mem_eleven_successor_primes)

/-- Pair the modular test with the proof for each recorded prime divisor. -/
theorem eleven_checked_row_of_mem {xs : List (ℕ × ℕ)}
    (hArithmetic : xs.all (fun row => elevenSuccessorRowCheck row.1 row.2) = true)
    (hPrimes : xs.all (fun row => elevenSuccessorPrimes.contains row.2) = true)
    {row : ℕ × ℕ} (hMem : row ∈ xs) :
    elevenSuccessorRowCheck row.1 row.2 = true ∧ row.2.Prime := by
  exact ⟨List.all_eq_true.mp hArithmetic row hMem,
    prime_of_mem_eleven_successor_primes (List.contains_iff_mem.mp (List.all_eq_true.mp hPrimes row hMem))⟩

end OMA.Erdos1052Z11NearElevenRowsWithPrimes
