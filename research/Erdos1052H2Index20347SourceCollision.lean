import Erdos1052H2IndexRefinement24576
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2Index20347SourceCollision

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052H2IndexRefinement24576
  (candidatePrimeIndicesBelow24576 prime_index_eq_three_or_candidate_or_ge_24576)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

private theorem binary_factor : 732493 ∣ 4 ^ (20347 : ℕ) + 1 := by
  have hmod := (squarePower_modEq 732493 4 15 20347 (by decide)).symm.add_right 1
  have hcheck : (squarePower 732493 4 15 20347 + 1) % 732493 = 0 := by decide
  exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (by simpa [Nat.ModEq] using hcheck))

/-- The binary factor 732493 forces the simple prime 13 down its successor chain.
Both then supply 7, which is impossible. -/
theorem index_20347_not_dvd_half {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ¬ 20347 ∣ m / 2 := by
  intro hD
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  have hRoot : 732493 ∈ P :=
    F2 732493 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      (binary_factor.trans (pow_add_one_dvd_of_dvd_half hm4 hD))
  have h52321 : 52321 ∈ P :=
    F1 52321 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      732493 hRoot (by decide)
  have h26161 : 26161 ∈ P :=
    F1 26161 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      52321 h52321 (by decide)
  have h103 : 103 ∈ P :=
    F1 103 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      26161 h26161 (by decide)
  have h13 : 13 ∈ P :=
    F1 13 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      103 h103 (by decide)
  have hSame := F3 7 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
    13 h13 732493 hRoot (by decide) (by decide)
  exact (by decide : (13 : ℕ) ≠ 732493) hSame

/-- This obstruction also holds when the valuation is not divisible by three. -/
theorem index_20347_not_dvd_valuation_half {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) : ¬ 20347 ∣ padicValNat 2 n / 2 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact index_20347_not_dvd_half hZ hP E h4

/-- The candidates below 24576 after removing 20347. -/
def refinedPrimeIndicesBelow24576 : List ℕ :=
  candidatePrimeIndicesBelow24576.filter fun d => d != 20347

theorem refined_prime_candidates_count : refinedPrimeIndicesBelow24576.length = 70 := by decide

theorem prime_index_eq_three_or_refined_or_ge_24576 {m e z d : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hd : d.Prime) (hdiv : d ∣ m / 2) :
    d = 3 ∨ d ∈ refinedPrimeIndicesBelow24576 ∨ 24576 ≤ d := by
  rcases prime_index_eq_three_or_candidate_or_ge_24576 hZ hP E hm4 hd hdiv with h | h | h
  · exact Or.inl h
  · have hne : d ≠ 20347 := fun he =>
      index_20347_not_dvd_half hZ hP E hm4 (he ▸ hdiv)
    exact Or.inr (Or.inl (List.mem_filter.mpr ⟨h, by simpa using hne⟩))
  · exact Or.inr (Or.inr h)

end OMA.Erdos1052H2Index20347SourceCollision
