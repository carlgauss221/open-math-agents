import Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinaryPrimeWindowCheck

open private primeIndexCheck primeIndexCheck_spec from Erdos1052Z11NearPrimeElevenPeriodicIndexCheck

set_option Elab.async false
set_option maxRecDepth 16000

/-- The factorial-based prime test in the binary half-index window. -/
def nearBinaryPrimeIndexPass (s : ℕ) : Bool :=
  primeIndexCheck s

theorem near_binary_prime_index_pass_iff {s : ℕ} (hHi : s ≤ 106835) :
    nearBinaryPrimeIndexPass s = true ↔ s.Prime :=
  primeIndexCheck_spec (hHi.trans (by decide))

/-- Enumerate primes in one half-open interval of the binary half-index window. -/
def nearBinaryPrimeIndexRange (start length : ℕ) : List ℕ :=
  (List.range' start length).filter nearBinaryPrimeIndexPass

theorem mem_near_binary_prime_index_range {s start length : ℕ} (hHi : s ≤ 106835) :
    s ∈ nearBinaryPrimeIndexRange start length ↔ start ≤ s ∧ s < start + length ∧ s.Prime := by
  simp only [nearBinaryPrimeIndexRange, List.mem_filter, List.mem_range'_1,
    near_binary_prime_index_pass_iff hHi, and_assoc]

theorem near_binary_prime_index_range_nodup (start length : ℕ) :
    (nearBinaryPrimeIndexRange start length).Nodup :=
  (List.nodup_range' (s := start) (n := length)).filter _

theorem nearBinaryPrimeIndexRange_length_add (start left right : ℕ) :
    (nearBinaryPrimeIndexRange start (left + right)).length =
      (nearBinaryPrimeIndexRange start left).length +
        (nearBinaryPrimeIndexRange (start + left) right).length := by
  unfold nearBinaryPrimeIndexRange
  rw [← List.range'_append_1, List.filter_append, List.length_append]

#print axioms mem_near_binary_prime_index_range
#print axioms nearBinaryPrimeIndexRange_length_add

end OMA.Erdos1052Z11NearBinaryPrimeWindowCheck
