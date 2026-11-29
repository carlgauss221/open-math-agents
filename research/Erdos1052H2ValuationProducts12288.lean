import Erdos1052H2IndexRefinement12288
import Erdos1052H2AdditionalIndexExclusions12288
import Erdos1052H2AdditionalIndexExclusions10240
import Erdos1052H2ValuationPrimeFactors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2ValuationProducts12288

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement12288
  (candidatePrimeIndicesBelow12288 prime_index_eq_three_or_candidate_or_ge_12288)
open OMA.Erdos1052H2AdditionalIndexExclusions12288 (excludedCompositeIndices certificates_exclude)
open OMA.Erdos1052H2ValuationPrimeFactors
  (valuationIndexCoprimeToThree divisor_is_prime_or_product_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private valuation_index_properties from Erdos1052H2ValuationPrimeFactors
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

private theorem prime_factor_mem {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hp : p.Prime) (hpD : p ∣ m / 2)
    (hlo : 2657 ≤ p) (hhi : p < 12288) : p ∈ candidatePrimeIndicesBelow12288 := by
  rcases prime_index_eq_three_or_candidate_or_ge_12288 hZ hP E hm hp hpD with h | h | h
  · omega
  · exact h
  · omega

/-- The finite set of surviving two-prime products below 2657 * 12288. -/
private def allCompositeCandidatesBelow2657Times12288 : Finset ℕ :=
  ((candidatePrimeIndicesBelow12288.toFinset.product candidatePrimeIndicesBelow12288.toFinset).image
    (fun pq => pq.1 * pq.2)).filter (fun k => k < 2657 * 12288)

/-- The products surviving the geometric factor certificates. -/
def compositeCandidatesBelow2657Times12288 : Finset ℕ :=
  allCompositeCandidatesBelow2657Times12288.filter (fun k => k ∉ excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions10240.excludedCompositeIndices)

set_option maxRecDepth 32768 in
theorem composite_candidates_count : compositeCandidatesBelow2657Times12288.card = 16 := by
  decide

-- Ten composite indices remain below the previous smaller product bound.
set_option maxRecDepth 32768 in
theorem composite_count_below_previous_bound :
    (compositeCandidatesBelow2657Times12288.filter (fun k => k < 2657 * 10240)).card = 10 := by
  decide

/-- Below the extended product bound, a composite divisor coprime to three
is a product of two of the remaining prime candidates. -/
theorem divisor_prime_or_in_finite_products {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 2657 * 12288) : k.Prime ∨ k ∈ compositeCandidatesBelow2657Times12288 := by
  rcases divisor_is_prime_or_product_of_two hZ hP E hm hk hkd hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, hp0, hq0, hEq, _, _⟩
  · exact Or.inl hp
  right
  have hpHi : p < 12288 := by
    by_contra! h
    have hj := Nat.mul_le_mul h hq0
    rw [← hEq, Nat.mul_comm 12288 2657] at hj
    exact (not_le_of_gt hlt) hj
  have hqHi : q < 12288 := by
    by_contra! h
    have hj := Nat.mul_le_mul hp0 h
    rw [← hEq] at hj
    exact (not_le_of_gt hlt) hj
  have hpD : p ∣ k := ⟨q, hEq⟩
  have hqD : q ∣ k := ⟨p, by simpa only [Nat.mul_comm] using hEq⟩
  have hpList := prime_factor_mem hZ hP E hm hp (hpD.trans hkd) hp0 hpHi
  have hqList := prime_factor_mem hZ hP E hm hq (hqD.trans hkd) hq0 hqHi
  have hkMem : k ∈ allCompositeCandidatesBelow2657Times12288 :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(p, q), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hpList, List.mem_toFinset.mpr hqList⟩, hEq.symm⟩, hlt⟩
  have hkEx : k ∉ excludedCompositeIndices := fun h =>
    certificates_exclude hZ hP E hm k (List.mem_append.mpr (Or.inr h)) hkd
  have hkOldEx : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions10240.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions10240.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  exact Finset.mem_filter.mpr ⟨hkMem, hkEx, hkOldEx⟩

/-- Below 12288^2 a composite divisor coprime to three has a prime factor from the candidate list. -/
theorem divisor_prime_or_has_candidate_factor {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 12288 ^ 2) : k.Prime ∨ ∃ p ∈ candidatePrimeIndicesBelow12288, p ∣ k := by
  rcases divisor_is_prime_or_product_of_two hZ hP E hm hk hkd hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, hp0, hq0, hEq, _, _⟩
  · exact Or.inl hp
  right
  have hpD : p ∣ k := ⟨q, hEq⟩
  have hqD : q ∣ k := ⟨p, by simpa only [Nat.mul_comm] using hEq⟩
  by_cases hpHi : p < 12288
  · exact ⟨p, prime_factor_mem hZ hP E hm hp (hpD.trans hkd) hp0 hpHi, hpD⟩
  have hqHi : q < 12288 := by
    by_contra! h
    have hj := Nat.mul_le_mul (le_of_not_gt hpHi) h
    rw [← hEq] at hj
    exact (not_le_of_gt hlt) (by simpa only [pow_two] using hj)
  exact ⟨q, prime_factor_mem hZ hP E hm hq (hqD.trans hkd) hq0 hqHi, hqD⟩

/-- For the half-valuation with its factor three removed, the extended
product bound leaves sixteen composite possibilities. -/
theorem valuation_prime_or_in_finite_products {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let k := valuationIndexCoprimeToThree (padicValNat 2 n)
    k < 2657 * 12288 → (k.Prime ∨ k ∈ compositeCandidatesBelow2657Times12288) := by
  dsimp only
  intro hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨hk, hkd, hk3⟩ := valuation_index_properties h4 hm (nine_not_dvd_half hZ hP E h4)
  exact divisor_prime_or_in_finite_products hZ hP E h4 hk hkd hk3 hlt

end OMA.Erdos1052H2ValuationProducts12288
