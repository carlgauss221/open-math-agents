import Erdos1052H2IndexRefinement28672
import Erdos1052H2AdditionalIndexExclusions28672
import Erdos1052H2AdditionalIndexExclusions10240
import Erdos1052H2AdditionalIndexExclusions12288
import Erdos1052H2AdditionalIndexExclusions16384
import Erdos1052H2AdditionalIndexExclusions18432
import Erdos1052H2AdditionalIndexExclusions20480
import Erdos1052H2AdditionalIndexExclusions22528
import Erdos1052H2AdditionalIndexExclusions24576
import Erdos1052H2AdditionalIndexExclusions26624
import Erdos1052H2ValuationPrimeFactors
import Batteries.Tactic.OpenPrivate

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

namespace OMA.Erdos1052H2ValuationProducts28672

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement28672
  (candidatePrimeIndicesBelow28672 prime_index_eq_three_or_candidate_or_ge_28672)
open OMA.Erdos1052H2AdditionalIndexExclusions28672 (excludedCompositeIndices certificates_exclude)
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
    (hlo : 2657 ≤ p) (hhi : p < 28672) : p ∈ candidatePrimeIndicesBelow28672 := by
  rcases prime_index_eq_three_or_candidate_or_ge_28672 hZ hP E hm hp hpD with h | h | h
  · omega
  · exact h
  · omega

/-- The finite set of surviving two-prime products below 2657 * 28672. -/
private def allCompositeCandidatesBelow2657Times28672 : Finset ℕ :=
  ((candidatePrimeIndicesBelow28672.toFinset.product
    candidatePrimeIndicesBelow28672.toFinset).filter
    (fun pq => pq.1 * pq.2 < 2657 * 28672)).image (fun pq => pq.1 * pq.2)

/-- The products surviving the geometric factor certificates. -/
def compositeCandidatesBelow2657Times28672 : Finset ℕ :=
  allCompositeCandidatesBelow2657Times28672.filter (fun k => k ∉ excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions10240.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions12288.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions16384.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions18432.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions20480.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions22528.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions24576.excludedCompositeIndices ∧
    k ∉ OMA.Erdos1052H2AdditionalIndexExclusions26624.excludedCompositeIndices)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem composite_candidates_count : compositeCandidatesBelow2657Times28672.card = 133 := by
  decide

/-- Below the extended product bound, a composite divisor coprime to three
is a product of two of the remaining prime candidates. -/
theorem divisor_prime_or_in_finite_products {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 2657 * 28672) : k.Prime ∨ k ∈ compositeCandidatesBelow2657Times28672 := by
  rcases divisor_is_prime_or_product_of_two hZ hP E hm hk hkd hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, hp0, hq0, hEq, _, _⟩
  · exact Or.inl hp
  right
  have hpHi : p < 28672 := by
    by_contra! h
    have hj := Nat.mul_le_mul h hq0
    rw [← hEq, Nat.mul_comm 28672 2657] at hj
    exact (not_le_of_gt hlt) hj
  have hqHi : q < 28672 := by
    by_contra! h
    have hj := Nat.mul_le_mul hp0 h
    rw [← hEq] at hj
    exact (not_le_of_gt hlt) hj
  have hpD : p ∣ k := ⟨q, hEq⟩
  have hqD : q ∣ k := ⟨p, by simpa only [Nat.mul_comm] using hEq⟩
  have hpList := prime_factor_mem hZ hP E hm hp (hpD.trans hkd) hp0 hpHi
  have hqList := prime_factor_mem hZ hP E hm hq (hqD.trans hkd) hq0 hqHi
  have hkMem : k ∈ allCompositeCandidatesBelow2657Times28672 :=
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hpList, List.mem_toFinset.mpr hqList⟩,
        by simpa only [hEq] using hlt⟩, hEq.symm⟩
  have hkEx : k ∉ excludedCompositeIndices := fun h =>
    certificates_exclude hZ hP E hm k (List.mem_append.mpr (Or.inr h)) hkd
  have hkOldEx : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions10240.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions10240.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hkPrevEx : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions12288.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions12288.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hkOldestEx : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions16384.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions16384.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hk18432Ex : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions18432.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions18432.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hk20480Ex : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions20480.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions20480.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hk22528Ex : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions22528.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions22528.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hk24576Ex : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions24576.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions24576.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  have hk26624Ex : k ∉ OMA.Erdos1052H2AdditionalIndexExclusions26624.excludedCompositeIndices := fun h =>
    OMA.Erdos1052H2AdditionalIndexExclusions26624.certificates_exclude hZ hP E hm k
      (List.mem_append.mpr (Or.inr h)) hkd
  exact Finset.mem_filter.mpr
    ⟨hkMem, hkEx, hkOldEx, hkPrevEx, hkOldestEx, hk18432Ex, hk20480Ex, hk22528Ex, hk24576Ex, hk26624Ex⟩

/-- Below 28672^2 a composite divisor coprime to three has a prime factor from the candidate list. -/
theorem divisor_prime_or_has_candidate_factor {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 28672 ^ 2) : k.Prime ∨ ∃ p ∈ candidatePrimeIndicesBelow28672, p ∣ k := by
  rcases divisor_is_prime_or_product_of_two hZ hP E hm hk hkd hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, hp0, hq0, hEq, _, _⟩
  · exact Or.inl hp
  right
  have hpD : p ∣ k := ⟨q, hEq⟩
  have hqD : q ∣ k := ⟨p, by simpa only [Nat.mul_comm] using hEq⟩
  by_cases hpHi : p < 28672
  · exact ⟨p, prime_factor_mem hZ hP E hm hp (hpD.trans hkd) hp0 hpHi, hpD⟩
  have hqHi : q < 28672 := by
    by_contra! h
    have hj := Nat.mul_le_mul (le_of_not_gt hpHi) h
    rw [← hEq] at hj
    exact (not_le_of_gt hlt) (by simpa only [pow_two] using hj)
  exact ⟨q, prime_factor_mem hZ hP E hm hq (hqD.trans hkd) hq0 hqHi, hqD⟩

/-- For the half-valuation with its factor three removed, the extended
product bound leaves 133 composite possibilities. -/
theorem valuation_prime_or_in_finite_products {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let k := valuationIndexCoprimeToThree (padicValNat 2 n)
    k < 2657 * 28672 → (k.Prime ∨ k ∈ compositeCandidatesBelow2657Times28672) := by
  dsimp only
  intro hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨hk, hkd, hk3⟩ := valuation_index_properties h4 hm (nine_not_dvd_half hZ hP E h4)
  exact divisor_prime_or_in_finite_products hZ hP E h4 hk hkd hk3 hlt

end OMA.Erdos1052H2ValuationProducts28672
