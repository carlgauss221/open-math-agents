import Mathlib

namespace OMA.Erdos1052Z11FastPrimeCheck20538

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private def smallPrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private theorem small_coverage :
    ((List.range' 2 142).all fun p => decide (p ∈ smallPrimes) ||
      ([2, 3, 5, 7, 11] : List ℕ).any fun d => decide (1 < d ∧ d < p ∧ p % d = 0)) = true := by
  decide +kernel

private theorem covers_small_primes {p : ℕ} (hp : p.Prime) (hBound : p < 144) :
    p ∈ smallPrimes := by
  have hpRange : p ∈ List.range' 2 142 := List.mem_range'_1.mpr ⟨hp.two_le, hBound⟩
  have h := List.all_eq_true.mp small_coverage p hpRange
  rcases Bool.or_eq_true_iff.mp h with hMem | hSmallDiv
  · exact of_decide_eq_true hMem
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hSmallDiv
    obtain ⟨hdLo, hdHi, hdDvd⟩ := of_decide_eq_true hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdDvd) with hOne | hEq
    · omega
    · omega

private theorem small_primes_bounds :
    (smallPrimes.all fun t => decide (1 < t ∧ t < 144)) = true := by
  decide +kernel

/-- Trial division by the primes below 144 suffices for this interval. -/
def fastPrimeCheck (n : ℕ) : Bool := smallPrimes.all fun d => decide (n % d ≠ 0)

theorem fast_prime_check_iff {n : ℕ} (hnLo : 1382 ≤ n) (hnHi : n < 20538) :
    fastPrimeCheck n = true ↔ n.Prime := by
  constructor
  · intro hCheck
    by_contra hNotPrime
    have hMinPrime := Nat.minFac_prime (show n ≠ 1 by omega)
    have hMinSqrt : n.minFac ≤ n.sqrt :=
      Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hNotPrime)
    have hMinBound : n.minFac < 144 :=
      hMinSqrt.trans_lt (Nat.sqrt_lt.mpr (by omega))
    have hMem := covers_small_primes hMinPrime hMinBound
    have hRem := List.all_eq_true.mp hCheck n.minFac hMem
    exact of_decide_eq_true hRem (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hPrime
    apply List.all_eq_true.mpr
    intro d hd
    have hdBounds := of_decide_eq_true (List.all_eq_true.mp small_primes_bounds d hd)
    apply decide_eq_true
    intro hZero
    rcases (Nat.dvd_prime hPrime).mp (Nat.dvd_of_mod_eq_zero hZero) with hOne | hEq
    · omega
    · omega

end OMA.Erdos1052Z11FastPrimeCheck20538
