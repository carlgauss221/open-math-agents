import Erdos1052Z11PrimeBinarySeedOrder
import Erdos1052Z11NearFiveCandidateSupport
import Erdos1052Z11NearFiveBinaryOrderChecks
import Erdos1052Z11NearFiveSmallBinaryProduct
import Erdos1052Z11NearNineBinaryIndexCatalogs
import Erdos1052Z11SmallBinarySupportThresholds

namespace OMA.Erdos1052Z11NearFirstFiveValuationBounds

open scoped BigOperators
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearFifthCandidateCases (nearFifthCandidates)
open OMA.Erdos1052Z11SingleSophieEndpointCatalogs (nearSingleSophieEndpointBinaryIndices)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11PrimeBinarySeedOrder (four_mul_index_dvd_prime_sub_one_of_binary_seed)
open OMA.Erdos1052Z11NearFiveCandidateSupport
  (nearFirstFourCandidateList near_first_four_candidate_mem near_fifth_candidate_core_or_source)
open OMA.Erdos1052Z11NearFiveBinaryOrderChecks
  (near_first_four_order_check near_fifth_core_order_check
    near_fifth_source_order_check near_endpoint_binary_index_prime_of_mem)
open OMA.Erdos1052Z11NearFiveSmallBinaryProduct (core45_near_small_binary_support_le_315)
open OMA.Erdos1052Z11NearNineBinaryIndexCatalogs (nearSingleSophieNineBinaryIndices)
open OMA.Erdos1052Z11SmallBinarySupportRows (nearSmallBinarySupportRows)
open OMA.Erdos1052Z11SmallBinarySupportThresholds
  (core45_near_small_binary_support_threshold core45_near_small_binary_endpoint_valuation_bounds)
open OMA.Erdos1052Z11FiveLargeHalfIndexPairs
  (nearFiveLargeHalfIndexPairs core45_near_five_large_half_index_pair_mem)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 8500

/-- The first five exterior catalogs beyond a close prime supply no
divisors of the binary seed in the endpoint index window. -/
theorem near_first_five_candidates_outside_binary {m b c p q r s t : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hm4 : m % 4 = 2) (hs : m / 2 ∈ nearSingleSophieEndpointBinaryIndices)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hsFourth : s ∈ nearFourthCandidates b c p q r)
    (ht : t ∈ nearFifthCandidates b c p q r s) (htHi : t < 22 * 10 ^ 26) :
    ∀ x ∈ ([p, q, r, s, t] : List ℕ), x.Prime → ¬ x ∣ 2 ^ m + 1 := by
  obtain ⟨hsPrime, hsOdd⟩ := near_endpoint_binary_index_prime_of_mem hs
  have hmEq : 2 * (m / 2) = m := by omega
  have hOrder {x : ℕ} (hxPrime : x.Prime) (hxLo : 5 < x)
      (hxDvd : x ∣ 2 ^ m + 1) :
      (4 * (m / 2)) ∣ x - 1 :=
    four_mul_index_dvd_prime_sub_one_of_binary_seed hxPrime hxLo hsPrime hsOdd
      (by simpa only [hmEq] using hxDvd)
  intro x hx hxPrime hxDvd
  obtain ⟨hpList, hqList, hrList, hsList⟩ := near_first_four_candidate_mem hp hq hr hsFourth
  have hEarlier {d : ℕ} (hd : d ∈ ([p, q, r, s] : List ℕ)) :
      d ∈ nearFirstFourCandidateList b c := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hpList
    · exact hqList
    · exact hrList
    · exact hsList
  by_cases hxt : x = t
  · subst x
    rcases near_fifth_candidate_core_or_source ht with hCoreLow | hCoreHigh | hSource
    · obtain ⟨hLo, hNo⟩ := near_fifth_core_order_check hb hc hs (Or.inl hCoreLow)
      exact hNo (hOrder hxPrime hLo hxDvd)
    · obtain ⟨hLo, hNo⟩ := near_fifth_core_order_check hb hc hs (Or.inr hCoreHigh)
      exact hNo (hOrder hxPrime hLo hxDvd)
    · obtain ⟨d, hd, a, j, ha, hj, hShape⟩ := hSource
      have hd' := hEarlier hd
      have hdLo := (near_first_four_order_check hb hc hs hd').1
      have hMin : 2 * d ≤ 2 ^ a * 11 ^ j * d := by
        apply Nat.mul_le_mul_right
        exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      have htLo : 5 < t := by omega
      have htOrder := hOrder hxPrime htLo hxDvd
      have hFour : 4 ∣ t - 1 := (dvd_mul_right 4 (m / 2)).trans htOrder
      have haOne : a = 1 := by
        by_contra hNe
        have haTwo : 2 ≤ a := by omega
        have hPow : 4 ∣ (2 : ℕ) ^ a := Nat.pow_dvd_pow 2 haTwo
        have hFourPlus : 4 ∣ t + 1 := by
          rw [hShape]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hPow _) _
        have hmMinus := Nat.dvd_iff_mod_eq_zero.mp hFour
        have hmPlus := Nat.dvd_iff_mod_eq_zero.mp hFourPlus
        omega
      rw [haOne, pow_one] at hShape
      have htEq : t = 2 * 11 ^ j * d - 1 := by omega
      have htGt3 : 3 < t := by omega
      exact near_fifth_source_order_check hb hc hs hd' hj
        (htEq ▸ htGt3) (htEq ▸ htHi) (htEq ▸ hxPrime) (htEq ▸ htOrder)
  · have hxEarlier : x ∈ ([p, q, r, s] : List ℕ) := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, hxt] using hx
    obtain ⟨hxLo, hxNo⟩ := near_first_four_order_check hb hc hs (hEarlier hxEarlier)
    exact hxNo (hOrder hxPrime hxLo hxDvd)

/-- The close prime and the five least exteriors beyond it are absent from
the binary seed. At most seven small primes can then support that seed. -/
theorem core45_near_small_binary_support_le_315_of_five_large {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Q := T.filter (fun p => p ∣ (2 ^ padicValNat 2 n + 1) / 5)
    T.card ≤ 18 → G.card ≤ 5 → (∏ p ∈ S ∩ Q, p) ≤ 10 ^ 315 := by
  dsimp only
  intro hCount hG
  have hs := (core45_near_small_binary_endpoint_valuation_bounds
    h hS hm4 he4 hb hCore hc hcD hCount hG).1
  exact core45_near_small_binary_support_le_315 h hS hm4 he4 hb hCore hc hcD
    (fun hp hq hr hsFourth ht htHi => near_first_five_candidates_outside_binary
      hb hc hm4 hs hp hq hr hsFourth ht htHi) hCount

/-- With a close prime only nine binary half-indices remain in the five-large
window. The ceilings apply directly to the valuations of the original n. -/
theorem core45_near_first_five_valuation_bounds {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card ≤ 5 →
      padicValNat 2 n / 2 ∈ nearSingleSophieNineBinaryIndices ∧
        padicValNat 2 n ≤ 6166 ∧ n.factorization 11 ≤ 14802 := by
  dsimp only
  intro hCount hG
  have hs : padicValNat 2 n / 2 ≤ 3083 := by
    by_contra! hsHigh
    have hUpper := core45_near_small_binary_support_le_315_of_five_large
      h hS hm4 he4 hb hCore hc hcD hCount hG
    obtain ⟨k, a, hRow, _, _, hLower, _⟩ := core45_near_small_binary_support_threshold
      h hS hm4 he4 hb hCore hc hcD hCount hG
    have hRows : ∀ row ∈ nearSmallBinarySupportRows, 3083 < row.1 → 331 ≤ row.2.2 := by
      decide +kernel
    have hPow : (10 : ℕ) ^ 331 ≤ 10 ^ a :=
      Nat.pow_le_pow_right (by decide) (hRows _ hRow hsHigh)
    exact (hPow.trans_lt hLower).not_ge (hUpper.trans (by decide +kernel : (10 : ℕ) ^ 315 ≤ 10 ^ 331))
  have hPair := core45_near_five_large_half_index_pair_mem h hS hm4 he4 hb hCore hc hcD hCount hG
  rw [nearFiveLargeHalfIndexPairs, Finset.mem_filter, Finset.mem_product] at hPair
  have heUpper := hPair.2.2
  have hsMem : padicValNat 2 n / 2 ∈ nearSingleSophieNineBinaryIndices := by
    rw [nearSingleSophieNineBinaryIndices, Finset.mem_filter]
    exact ⟨hPair.1.1, hs⟩
  exact ⟨hsMem, by omega, by omega⟩

#print axioms near_first_five_candidates_outside_binary
#print axioms core45_near_small_binary_support_le_315_of_five_large
#print axioms core45_near_first_five_valuation_bounds

end OMA.Erdos1052Z11NearFirstFiveValuationBounds
