import Erdos1052Z11NearExactTenSeedRawSourceWindow
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSixthSourceCandidates

open OMA.Erdos1052Z11NearExactTenSeedTraversal (rawGcdSourceWindow)
open OMA.Erdos1052Z11NearExactTenSixthSourceCandidates (nearExactTenSixthSourceCandidates)
open private gcdWindowCandidate mem_raw_gcd_source_window from Erdos1052Z11NearExactTenSeedRawSourceWindow
open private sourceCandidateAt passesSourceSieve fermat_check_of_prime
  prime_coprime_small_prime_product from Erdos1052Z11NearExactTenSixthSourceCandidates

set_option exponentiation.threshold 512

private theorem passes_extended_source_sieve_of_prime {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 481 * 10 ^ 26) :
    passesSourceSieve x := by
  have hBits : x - 1 < 2 ^ 96 := (Nat.sub_le x 1).trans_lt (hxHi.trans (by decide +kernel))
  exact ⟨prime_coprime_small_prime_product hxPrime hxLo,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩

/-- Candidate successors of one earlier exterior prime. Only exponents in the
numeric window are tested, with the same small-prime and Fermat tests as before. -/
def nearExactTwelveSixthSourceCandidates (d : ℕ) : Finset ℕ :=
  ((rawGcdSourceWindow 30 9 (481 * 10 ^ 26) d
      41000000000000000000 (481 * 10 ^ 26 - 1)).filter
    fun x => decide (passesSourceSieve x)).toFinset

private theorem source_mem_of_sieve {d x a j : ℕ}
    (hxLo : 41000000000000000000 < x) (hxHi : x < 481 * 10 ^ 26)
    (ha : 0 < a) (hA : a ≤ 30) (hJ : j ≤ 8)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) (hSieve : passesSourceSieve x) :
    x ∈ nearExactTwelveSixthSourceCandidates d := by
  have hForm : 2 ^ (a - 1 + 1) * 11 ^ j * d - 1 = x := by
    rw [Nat.sub_add_cancel ha, ← hShape, Nat.add_sub_cancel]
  have hAt : gcdWindowCandidate (481 * 10 ^ 26) d (a - 1 + 1) j = some x := by
    unfold gcdWindowCandidate
    dsimp only
    rw [hForm]
    exact if_pos ⟨hxLo, hxHi, hSieve.1⟩
  have hI : a - 1 ∈ List.range 30 := List.mem_range.mpr (by omega)
  have hK : j ∈ List.range 9 := List.mem_range.mpr (by omega)
  have hUpper : x ≤ 481 * 10 ^ 26 - 1 := by omega
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨mem_raw_gcd_source_window hI hK hAt hForm hxLo hUpper, decide_eq_true hSieve⟩)

theorem near_exact_twelve_sixth_source_cases {d x a j : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 481 * 10 ^ 26)
    (ha : 0 < a) (hA : a ≤ 30) (hJ : j ≤ 8)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) :
    x ∈ nearExactTwelveSixthSourceCandidates d :=
  source_mem_of_sieve hxLo hxHi ha hA hJ hShape
    (passes_extended_source_sieve_of_prime hxPrime hxLo hxHi)

theorem near_exact_ten_sixth_source_subset (d : ℕ) :
    nearExactTenSixthSourceCandidates d ⊆ nearExactTwelveSixthSourceCandidates d := by
  intro x hx
  obtain ⟨i, hi, hRow⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  obtain ⟨j, hj, hAt⟩ := List.mem_filterMap.mp hRow
  unfold sourceCandidateAt at hAt
  dsimp only at hAt
  split at hAt
  · rename_i hTest
    have hForm := Option.some.inj hAt
    rw [hForm] at hTest
    have hShape : x + 1 = 2 ^ (i + 1) * 11 ^ j * d := by omega
    have hI := List.mem_range.mp hi
    have hJ := List.mem_range.mp hj
    exact source_mem_of_sieve hTest.1 (hTest.2.1.trans (by decide +kernel))
      (Nat.succ_pos i) (by omega) (by omega) hShape hTest.2.2
  · contradiction

end OMA.Erdos1052Z11NearExactTwelveSixthSourceCandidates
