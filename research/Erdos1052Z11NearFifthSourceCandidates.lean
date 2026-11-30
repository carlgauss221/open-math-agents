import Erdos1052PrimeIndexCertificates
import Mathlib.Data.Finset.Card
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFifthSourceCandidates

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

/-- The product of primes at most 97, written as two factors below the minimum candidate. -/
private def smallPrimeProduct : ℕ := 32589158477190044730 * 70746471270782959

private def passesSourceSieve (x : ℕ) : Prop :=
  x.gcd smallPrimeProduct = 1 ∧
    squarePower x 2 92 (x - 1) % x = 1 % x ∧
    squarePower x 3 92 (x - 1) % x = 1 % x

private instance (x : ℕ) : Decidable (passesSourceSieve x) := by
  unfold passesSourceSieve
  infer_instance

private theorem fermat_check_of_prime {x base : ℕ} (hxPrime : x.Prime)
    (hBase : 0 < base) (hBaseLt : base < x) (hBits : x - 1 < 2 ^ 92) :
    squarePower x base 92 (x - 1) % x = 1 % x := by
  have hNotDvd : ¬ x ∣ base := fun h => (not_le_of_gt hBaseLt) (Nat.le_of_dvd hBase h)
  have hCoprime := (hxPrime.coprime_iff_not_dvd.mpr hNotDvd).symm
  exact (squarePower_modEq x base 92 (x - 1) hBits).trans
    (Nat.ModEq.pow_card_sub_one_eq_one hxPrime hCoprime)

private theorem passes_source_sieve_of_prime {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 22 * 10 ^ 26) :
    passesSourceSieve x := by
  have hCoprime {k : ℕ} (hk : 0 < k) (hkx : k < x) : x.Coprime k :=
    hxPrime.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hkx) (Nat.le_of_dvd hk hd))
  have hG : x.Coprime smallPrimeProduct :=
    (hCoprime (k := 32589158477190044730) (by decide) (by omega)).mul_right
      (hCoprime (k := 70746471270782959) (by decide) (by omega))
  have hBits : x - 1 < 2 ^ 92 := (Nat.sub_le x 1).trans_lt
    (hxHi.trans (by decide +kernel))
  exact ⟨hG, fermat_check_of_prime hxPrime (by decide) (by omega) hBits,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩

private def sourceCandidateAt (d a j : ℕ) : Option ℕ :=
  let x := 2 ^ a * 11 ^ j * d - 1
  if 41000000000000000000 < x ∧ x < 22 * 10 ^ 26 ∧ passesSourceSieve x then some x else none

/-- Candidates with successor (2^a 11^j d), passing the small-prime and Fermat tests. -/
def nearFifthSourceCandidates (d : ℕ) : Finset ℕ :=
  ((List.range 25).flatMap fun i => (List.range 8).filterMap (sourceCandidateAt d (i + 1))).toFinset

/-- Every prime of the indicated shape and size passes the tests. -/
theorem near_fifth_source_cases {d x a j : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 22 * 10 ^ 26)
    (ha : 0 < a) (hA : a ≤ 25) (hJ : j ≤ 7)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) : x ∈ nearFifthSourceCandidates d := by
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  unfold sourceCandidateAt
  rw [Nat.sub_add_cancel ha, ← hShape, Nat.add_sub_cancel]
  exact if_pos ⟨hxLo, hxHi, passes_source_sieve_of_prime hxPrime hxLo hxHi⟩

end OMA.Erdos1052Z11NearFifthSourceCandidates
