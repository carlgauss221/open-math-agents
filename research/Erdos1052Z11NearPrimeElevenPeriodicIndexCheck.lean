import Erdos1052Z11NearPrimeElevenPeriodicRows
import Mathlib.Data.Nat.Prime.Factorial

namespace OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck

open OMA.Erdos1052Z11NearPrimeElevenPeriodicRows (nearPrimeElevenPeriodicRows)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def primeIndexCheck (t : ℕ) : Bool :=
  if t ≤ 353 then decide t.Prime else t.gcd (Nat.factorial 353) == 1

private theorem primeIndexCheck_spec {t : ℕ} (hHi : t ≤ 124933) :
    primeIndexCheck t = true ↔ t.Prime := by
  unfold primeIndexCheck
  split
  · simp
  · rename_i hLarge
    rw [beq_iff_eq]
    change Nat.Coprime t (Nat.factorial 353) ↔ t.Prime
    constructor
    · intro hCoprime
      by_contra hComposite
      have hSquare := Nat.minFac_sq_le_self (by omega : 0 < t) hComposite
      have hMin : t.minFac ≤ 353 := by
        by_contra! hMin
        have hImpossible : 125316 ≤ t := (Nat.pow_le_pow_left (by omega : 354 ≤ t.minFac) 2).trans hSquare
        omega
      exact ((Nat.coprime_factorial_iff (by omega : t ≠ 1)).mp hCoprime).not_ge hMin
    · intro hPrime
      exact hPrime.coprime_factorial_of_lt (by omega)

/-- A half-index passes the prime test and avoids every certified periodic obstruction. -/
def nearPrimeElevenIndexPass (t : ℕ) : Bool :=
  primeIndexCheck t &&
    nearPrimeElevenPeriodicRows.all (fun (_,d,a) => t % d != a)

/-- Enumerate the admissible half-indices in one half-open interval. -/
def nearPrimeElevenIndexRange (start length : ℕ) : List ℕ :=
  (List.range' start length).filter nearPrimeElevenIndexPass

theorem mem_nearPrimeElevenIndexRange {t start length : ℕ} (hHi : t ≤ 124933) :
    t ∈ nearPrimeElevenIndexRange start length ↔
      start ≤ t ∧ t < start + length ∧ t.Prime ∧
        (∀ q d a : ℕ, (q,d,a) ∈ nearPrimeElevenPeriodicRows → t % d ≠ a) := by
  constructor
  · intro h
    obtain ⟨hRange,hPass⟩ := List.mem_filter.mp h
    obtain ⟨hLo,hUpper⟩ := List.mem_range'_1.mp hRange
    obtain ⟨hPrime,hRows⟩ := Bool.and_eq_true_iff.mp hPass
    refine ⟨hLo,hUpper,(primeIndexCheck_spec hHi).mp hPrime,?_⟩
    intro q d a hRow
    have hCheck := List.all_eq_true.mp hRows (q,d,a) hRow
    simpa using hCheck
  · rintro ⟨hLo,hUpper,hPrime,hRows⟩
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨hLo,hUpper⟩,?_⟩
    refine Bool.and_eq_true_iff.mpr ⟨(primeIndexCheck_spec hHi).mpr hPrime,?_⟩
    refine List.all_eq_true.mpr ?_
    intro row hRow
    rcases row with ⟨q,d,a⟩
    simpa using hRows q d a hRow

theorem nearPrimeElevenIndexRange_length_add (start left right : ℕ) :
    (nearPrimeElevenIndexRange start (left + right)).length =
      (nearPrimeElevenIndexRange start left).length +
        (nearPrimeElevenIndexRange (start + left) right).length := by
  unfold nearPrimeElevenIndexRange
  rw [← List.range'_append_1, List.filter_append, List.length_append]

#print axioms mem_nearPrimeElevenIndexRange
#print axioms nearPrimeElevenIndexRange_length_add

end OMA.Erdos1052Z11NearPrimeElevenPeriodicIndexCheck
