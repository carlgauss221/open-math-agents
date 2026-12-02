import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck

set_option Elab.async false
set_option maxRecDepth 16000

/-- Trial division through 495 suffices for the entire eleven half-index window. -/
def nearElevenWidePrimeIndexPass (t : ℕ) : Bool :=
  if t ≤ 495 then decide t.Prime else t.gcd (Nat.factorial 495) == 1

theorem near_eleven_wide_prime_index_pass_iff {t : ℕ} (hHi : t ≤ 245817) :
    nearElevenWidePrimeIndexPass t = true ↔ t.Prime := by
  unfold nearElevenWidePrimeIndexPass
  split
  · simp
  · rename_i hLarge
    rw [beq_iff_eq]
    change Nat.Coprime t (Nat.factorial 495) ↔ t.Prime
    constructor
    · intro hCoprime
      by_contra hComposite
      have hSquare := Nat.minFac_sq_le_self (by omega : 0 < t) hComposite
      have hMin : t.minFac ≤ 495 := by
        by_contra! hMin
        have hImpossible : 246016 ≤ t :=
          (Nat.pow_le_pow_left (by omega : 496 ≤ t.minFac) 2).trans hSquare
        omega
      exact ((Nat.coprime_factorial_iff (by omega : t ≠ 1)).mp hCoprime).not_ge hMin
    · intro hPrime
      exact hPrime.coprime_factorial_of_lt (by omega)

/-- Enumerate all primes in one half-open interval of the eleven window. -/
def nearElevenWidePrimeRange (start length : ℕ) : List ℕ :=
  (List.range' start length).filter nearElevenWidePrimeIndexPass

theorem mem_near_eleven_wide_prime_range {t start length : ℕ} (hHi : t ≤ 245817) :
    t ∈ nearElevenWidePrimeRange start length ↔ start ≤ t ∧ t < start + length ∧ t.Prime := by
  simp only [nearElevenWidePrimeRange, List.mem_filter, List.mem_range'_1,
    near_eleven_wide_prime_index_pass_iff hHi, and_assoc]

theorem near_eleven_wide_prime_range_nodup (start length : ℕ) :
    (nearElevenWidePrimeRange start length).Nodup :=
  (List.nodup_range' (s := start) (n := length)).filter _

theorem nearElevenWidePrimeRange_length_add (start left right : ℕ) :
    (nearElevenWidePrimeRange start (left + right)).length =
      (nearElevenWidePrimeRange start left).length +
        (nearElevenWidePrimeRange (start + left) right).length := by
  unfold nearElevenWidePrimeRange
  rw [← List.range'_append_1, List.filter_append, List.length_append]

#print axioms near_eleven_wide_prime_index_pass_iff
#print axioms nearElevenWidePrimeRange_length_add

end OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
