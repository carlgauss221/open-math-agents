import Erdos1052H2IndexRefinement30720
import Erdos1052H2RefinedValuationProducts28672
import Batteries.Tactic.OpenPrivate

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace OMA.Erdos1052H2ValuationProducts30720

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement30720
  (candidatePrimeIndicesBelow30720 prime_index_eq_three_or_candidate_or_ge_30720)
open OMA.Erdos1052H2AdditionalIndexExclusions30720 (excludedCompositeIndices certificates_exclude)
open OMA.Erdos1052H2ValuationProducts28672 (compositeCandidatesBelow2657Times28672)
open OMA.Erdos1052H2RefinedValuationProducts28672
  (refinedCompositeCandidatesBelow2657Times28672 refined_composite_candidates_count
    divisor_prime_or_in_refined_products)
open OMA.Erdos1052H2ValuationPrimeFactors
  (valuationIndexCoprimeToThree divisor_is_prime_or_product_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private allCompositeCandidatesBelow2657Times28672 from Erdos1052H2ValuationProducts28672
open private valuation_index_properties from Erdos1052H2ValuationPrimeFactors
open private nine_not_dvd_half from Erdos1052H2PrimeHalfBelowSquare

private theorem prime_factor_mem {m e z p : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hp : p.Prime) (hpD : p ∣ m / 2)
    (hlo : 2657 ≤ p) (hhi : p < 30720) : p ∈ candidatePrimeIndicesBelow30720 := by
  rcases prime_index_eq_three_or_candidate_or_ge_30720 hZ hP E hm hp hpD with h | h | h
  · omega
  · exact h
  · omega

/-- Products in the newly covered interval. -/
private def highCompositeCandidates : Finset ℕ :=
  ((candidatePrimeIndicesBelow30720.toFinset.product candidatePrimeIndicesBelow30720.toFinset).filter
    (fun pq => 2657 * 28672 ≤ pq.1 * pq.2 ∧ pq.1 * pq.2 < 2657 * 30720)).image
      (fun pq => pq.1 * pq.2)

private def newCompositeCandidates : Finset ℕ :=
  highCompositeCandidates.filter fun k => k ∉ excludedCompositeIndices

/-- The refined previous set together with the new candidates. -/
def compositeCandidatesBelow2657Times30720 : Finset ℕ :=
  refinedCompositeCandidatesBelow2657Times28672 ∪ newCompositeCandidates

private theorem old_candidate_lt {k : ℕ}
    (hk : k ∈ refinedCompositeCandidatesBelow2657Times28672) : k < 2657 * 28672 := by
  have hBase : k ∈ compositeCandidatesBelow2657Times28672 := (Finset.mem_sdiff.mp hk).1
  have hAll : k ∈ allCompositeCandidatesBelow2657Times28672 :=
    (Finset.mem_filter.mp hBase).1
  obtain ⟨pq, hpq, he⟩ := Finset.mem_image.mp hAll
  have hlt : pq.1 * pq.2 < 2657 * 28672 := (Finset.mem_filter.mp hpq).2
  exact he ▸ hlt

private theorem candidate_ranges_disjoint :
    Disjoint refinedCompositeCandidatesBelow2657Times28672 newCompositeCandidates := by
  apply Finset.disjoint_left.mpr
  intro k hold hnew
  have hHigh : k ∈ highCompositeCandidates := (Finset.mem_filter.mp hnew).1
  obtain ⟨pq, hpq, he⟩ := Finset.mem_image.mp hHigh
  have hlo : 2657 * 28672 ≤ pq.1 * pq.2 := (Finset.mem_filter.mp hpq).2.1
  exact (not_lt_of_ge (he ▸ hlo)) (old_candidate_lt hold)

private theorem new_composite_candidates_count : newCompositeCandidates.card = 17 := by
  decide

theorem composite_candidates_count : compositeCandidatesBelow2657Times30720.card = 146 := by
  unfold compositeCandidatesBelow2657Times30720
  rw [Finset.card_union_of_disjoint candidate_ranges_disjoint,
    refined_composite_candidates_count, new_composite_candidates_count]

theorem divisor_prime_or_in_finite_products {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 2657 * 30720) : k.Prime ∨ k ∈ compositeCandidatesBelow2657Times30720 := by
  by_cases hlow : k < 2657 * 28672
  · rcases divisor_prime_or_in_refined_products hZ hP E hm hk hkd hk3 hlow with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_union.mpr (Or.inl h))
  rcases divisor_is_prime_or_product_of_two hZ hP E hm hk hkd hk3
      (hlt.trans (by decide)) with hp | ⟨p, q, hp, hq, hp0, hq0, hEq, _, _⟩
  · exact Or.inl hp
  right
  have hpHi : p < 30720 := by
    by_contra! h
    have hj := Nat.mul_le_mul h hq0
    rw [← hEq, Nat.mul_comm 30720 2657] at hj
    exact (not_le_of_gt hlt) hj
  have hqHi : q < 30720 := by
    by_contra! h
    have hj := Nat.mul_le_mul hp0 h
    rw [← hEq] at hj
    exact (not_le_of_gt hlt) hj
  have hpD : p ∣ k := ⟨q, hEq⟩
  have hqD : q ∣ k := ⟨p, by simpa only [Nat.mul_comm] using hEq⟩
  have hpList := prime_factor_mem hZ hP E hm hp (hpD.trans hkd) hp0 hpHi
  have hqList := prime_factor_mem hZ hP E hm hq (hqD.trans hkd) hq0 hqHi
  have hkMem : k ∈ highCompositeCandidates :=
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hpList, List.mem_toFinset.mpr hqList⟩,
        by simpa only [hEq] using And.intro (le_of_not_gt hlow) hlt⟩, hEq.symm⟩
  have hkEx : k ∉ excludedCompositeIndices := fun h =>
    certificates_exclude hZ hP E hm k (List.mem_append.mpr (Or.inr h)) hkd
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hkMem, hkEx⟩))

/-- For the half-valuation with its factor three removed, the extended
product bound leaves 146 composite possibilities. -/
theorem valuation_prime_or_in_finite_products {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) :
    let k := valuationIndexCoprimeToThree (padicValNat 2 n)
    k < 2657 * 30720 → (k.Prime ∨ k ∈ compositeCandidatesBelow2657Times30720) := by
  dsimp only
  intro hlt
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨hk, hkd, hk3⟩ := valuation_index_properties h4 hm (nine_not_dvd_half hZ hP E h4)
  exact divisor_prime_or_in_finite_products hZ hP E h4 hk hkd hk3 hlt

end OMA.Erdos1052H2ValuationProducts30720
