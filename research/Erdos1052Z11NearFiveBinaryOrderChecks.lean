import Erdos1052Z11NearBinaryOrderFirstNear
import Erdos1052Z11NearBinaryOrderFirstFarther
import Erdos1052Z11NearBinaryOrderSecondNear
import Erdos1052Z11NearBinaryOrderSecondFarther

namespace OMA.Erdos1052Z11NearFiveBinaryOrderChecks

open OMA.Erdos1052Z11NearBinaryOrderArithmetic
open OMA.Erdos1052Z11NearFiveCandidateSupport (nearFirstFourCandidateList)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreList)
open OMA.Erdos1052Z11NearFifthCoreCandidates (nearFifthHighCoreList)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (nearSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

private theorem order_certificates {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    coreOrderCheck (nearFirstFourCandidateList b c) = true ∧
    fifthCoreOrderCheck b c = true ∧ (List.range 8).all (sourceOrderCheck b c) = true := by
  have hbCases : ∀ b ∈ partners, b = 57541523965341613 ∨ b = 57541523968855453 := by
    decide +kernel
  have hcCases : ∀ c ∈ closePrimes, c = 25364273089539473407 ∨ c = 40509232342592651263 := by
    decide +kernel
  rcases hbCases b hb with rfl | rfl <;> rcases hcCases c hc with rfl | rfl
  · exact first_near_certificates
  · exact first_farther_certificates
  · exact second_near_certificates
  · exact second_farther_certificates

theorem near_endpoint_binary_index_prime_of_mem {s : ℕ}
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices) : s.Prime ∧ Odd s :=
  OMA.Erdos1052Z11NearBinaryOrderArithmetic.near_endpoint_binary_index_prime_of_mem hs

/-- The first four near exterior primes have no endpoint binary seed order. -/
theorem near_first_four_order_check {b c s p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices) (hp : p ∈ nearFirstFourCandidateList b c) :
    5 < p ∧ ¬ (4 * s) ∣ p - 1 :=
  result_of_core_order_check (order_certificates hb hc).1 hs hp

/-- Neither near fifth-position core catalog contains a candidate with endpoint binary seed order. -/
theorem near_fifth_core_order_check {b c s p : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices)
    (hp : p ∈ nearEightCoreList b c 4 ∨ p ∈ nearFifthHighCoreList b c) :
    5 < p ∧ ¬ (4 * s) ∣ p - 1 :=
  result_of_core_order_check (order_certificates hb hc).2.1 hs (List.mem_append.mpr hp)

/-- Near fifth-position primes with an exterior source have no endpoint binary seed order. -/
theorem near_fifth_source_order_check {b c s d j : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hs : s ∈ nearSingleSophieEndpointBinaryIndices) (hd : d ∈ nearFirstFourCandidateList b c)
    (hj : j ≤ 7) (hLo : 3 < 2 * 11 ^ j * d - 1) (hHi : 2 * 11 ^ j * d - 1 < 22 * 10 ^ 26)
    (hpPrime : (2 * 11 ^ j * d - 1).Prime) : ¬ (4 * s) ∣ (2 * 11 ^ j * d - 1) - 1 :=
  result_of_source_order_check
    (List.all_eq_true.mp (order_certificates hb hc).2.2 j (List.mem_range.mpr (by omega)))
    hs hd hLo hHi hpPrime

#print axioms near_endpoint_binary_index_prime_of_mem
#print axioms near_first_four_order_check
#print axioms near_fifth_core_order_check
#print axioms near_fifth_source_order_check

end OMA.Erdos1052Z11NearFiveBinaryOrderChecks
