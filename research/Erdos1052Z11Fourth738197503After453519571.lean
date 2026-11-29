import Erdos1052Z11FourthAfter453519571

namespace OMA.Erdos1052Z11Fourth738197503After453519571

open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11CompatibilityAfter10307263 (coreWithTwo)
open OMA.Erdos1052Z11NextUpperAfter453519571 (coreWith453)
open OMA.Erdos1052Z11FourthAfter453519571 (candidates fourth_divisor_cases)

/-- If the fourth simple prime cannot be 907039141, it must be 738197503. -/
theorem fourth_divisor_of_no_907039141 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hD : ∀ q ∈ coreWith103, q ∣ n) (h779 : 77948683 ∣ n) (h870 : 87093247 ∣ n)
    (h453 : 453519571 ∣ n)
    (hThird : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n →
      q ∉ coreWithTwo → 453519571 ≤ q)
    (hNoFourth907 : 907039141 ∣ n →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith453 → 907039141 ≤ q) →
      False) :
    (738197503 : ℕ).Prime ∧ 738197503 ∣ n ∧ 738197503 ∉ coreWith453 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ coreWith453 → 738197503 ≤ q := by
  obtain ⟨p, hpc, hp, hd, hout, hnext⟩ := fourth_divisor_cases h hS hm4 he4 hD h779 h870 h453 hThird
  have hcases : p = 738197503 ∨ p = 907039141 := by
    simpa only [candidates, Finset.mem_insert, Finset.mem_singleton] using hpc
  rcases hcases with rfl | rfl
  · exact ⟨hp, hd, hout, hnext⟩
  · exact (hNoFourth907 hd hnext).elim

end OMA.Erdos1052Z11Fourth738197503After453519571
