import Erdos1052Z11NearFifthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSixthSourceCandidates

open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private smallPrimeProduct from Erdos1052Z11NearFifthSourceCandidates

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 512

private def passesSourceSieve (x : ℕ) : Prop :=
  x.gcd smallPrimeProduct = 1 ∧
    squarePower x 2 96 (x - 1) % x = 1 % x ∧
    squarePower x 3 96 (x - 1) % x = 1 % x

private instance (x : ℕ) : Decidable (passesSourceSieve x) := by
  unfold passesSourceSieve
  infer_instance

private theorem fermat_check_of_prime {x base fuel : ℕ} (hxPrime : x.Prime)
    (hBase : 0 < base) (hBaseLt : base < x) (hBits : x - 1 < 2 ^ fuel) :
    squarePower x base fuel (x - 1) % x = 1 % x := by
  have hNotDvd : ¬ x ∣ base := fun h => (not_le_of_gt hBaseLt) (Nat.le_of_dvd hBase h)
  have hCoprime := (hxPrime.coprime_iff_not_dvd.mpr hNotDvd).symm
  exact (squarePower_modEq x base fuel (x - 1) hBits).trans
    (Nat.ModEq.pow_card_sub_one_eq_one hxPrime hCoprime)

private theorem prime_coprime_small_prime_product {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) : x.Coprime smallPrimeProduct := by
  have hCoprime {k : ℕ} (hk : 0 < k) (hkx : k < x) : x.Coprime k :=
    hxPrime.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hkx) (Nat.le_of_dvd hk hd))
  exact (hCoprime (k := 32589158477190044730) (by decide) (by omega)).mul_right
      (hCoprime (k := 70746471270782959) (by decide) (by omega))
private theorem passes_source_sieve_of_prime {x : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 41 * 10 ^ 27) :
    passesSourceSieve x := by
  have hBits : x - 1 < 2 ^ 96 := (Nat.sub_le x 1).trans_lt
    (hxHi.trans (by decide +kernel))
  exact ⟨prime_coprime_small_prime_product hxPrime hxLo, fermat_check_of_prime hxPrime (by decide) (by omega) hBits,
    fermat_check_of_prime hxPrime (by decide) (by omega) hBits⟩

private def sourceCandidateAt (d a j : ℕ) : Option ℕ :=
  let x := 2 ^ a * 11 ^ j * d - 1
  if 41000000000000000000 < x ∧ x < 41 * 10 ^ 27 ∧ passesSourceSieve x then some x else none

/-- Candidates with successor (2^a 11^j d), passing the small-prime and Fermat tests. -/
def nearExactTenSixthSourceCandidates (d : ℕ) : Finset ℕ :=
  ((List.range 29).flatMap fun i => (List.range 9).filterMap (sourceCandidateAt d (i + 1))).toFinset

/-- Every prime of the indicated shape and size passes the tests. -/
theorem near_exact_ten_sixth_source_cases {d x a j : ℕ} (hxPrime : x.Prime)
    (hxLo : 41000000000000000000 < x) (hxHi : x < 41 * 10 ^ 27)
    (ha : 0 < a) (hA : a ≤ 29) (hJ : j ≤ 8)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * d) : x ∈ nearExactTenSixthSourceCandidates d := by
  apply List.mem_toFinset.mpr
  apply List.mem_flatMap.mpr
  refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
  unfold sourceCandidateAt
  rw [Nat.sub_add_cancel ha, ← hShape, Nat.add_sub_cancel]
  exact if_pos ⟨hxLo, hxHi, passes_source_sieve_of_prime hxPrime hxLo hxHi⟩

end OMA.Erdos1052Z11NearExactTenSixthSourceCandidates
