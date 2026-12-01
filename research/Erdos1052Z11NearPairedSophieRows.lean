import Erdos1052Z11NearSophieSuccessorRows
import Erdos1052Z11NearPairedSophieWitnessPrimes

namespace OMA.Erdos1052Z11NearPairedSophieRows

open OMA.Erdos1052Z11NearSophieSuccessorRows
  (sophieSuccessorArithmeticCheck sophieSuccessorRowCheck sophie_successor_checked_of_arithmetic)
open OMA.Erdos1052Z11NearPairedSophieWitnessPrimes
  (pairedSophieWitnessPrimes prime_of_mem_paired_sophie_witness_primes)

/-- A paired row combines the previous sign's checked divisor with a checked opposite sign. -/
theorem paired_sophie_rows_checked {old : List (ℕ × Bool × ℕ)}
    {new : List (ℕ × Bool × ℕ × ℕ)}
    (hOld : old.all (fun row => sophieSuccessorRowCheck row.1 row.2.1 row.2.2) = true)
    (hInherited : new.all (fun row => old.contains (row.1, row.2.1, row.2.2.1)) = true)
    (hArithmetic : new.all (fun row =>
      sophieSuccessorArithmeticCheck row.1 (!row.2.1) row.2.2.2) = true)
    (hPrimes : new.all (fun row => pairedSophieWitnessPrimes.contains row.2.2.2) = true)
    {s : ℕ} {sign : Bool} {rFirst rOther : ℕ} (hRow : (s, sign, rFirst, rOther) ∈ new) :
    ∃ rp rm, sophieSuccessorRowCheck s true rp = true ∧
      sophieSuccessorRowCheck s false rm = true := by
  have hOldMem : (s, sign, rFirst) ∈ old :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hInherited _ hRow)
  have hFirst : sophieSuccessorRowCheck s sign rFirst = true :=
    List.all_eq_true.mp hOld _ hOldMem
  have hOtherPrime : rOther.Prime :=
    prime_of_mem_paired_sophie_witness_primes
      (List.contains_iff_mem.mp (List.all_eq_true.mp hPrimes _ hRow))
  have hOther : sophieSuccessorRowCheck s (!sign) rOther = true :=
    sophie_successor_checked_of_arithmetic (List.all_eq_true.mp hArithmetic _ hRow) hOtherPrime
  cases sign with
  | false => exact ⟨rOther, rFirst, hOther, hFirst⟩
  | true => exact ⟨rFirst, rOther, hFirst, hOther⟩

#print axioms paired_sophie_rows_checked

end OMA.Erdos1052Z11NearPairedSophieRows
