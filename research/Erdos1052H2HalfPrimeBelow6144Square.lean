import Erdos1052H2IndexRefinement6144

namespace OMA.Erdos1052H2HalfPrimeBelow6144Square

open scoped BigOperators
open OMA.Erdos1052H2IndexRefinement6144
  (candidatePrimeIndicesBelow6144 prime_index_eq_three_or_candidate_or_ge_6144)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- A divisor of half the valuation coprime to 3 is prime below the square bound
unless it contains a prime from the finite candidate list. -/
theorem divisor_is_prime_or_has_candidate {m e z k : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hk : 1 < k) (hkd : k ∣ m / 2) (hk3 : ¬ 3 ∣ k)
    (hlt : k < 6144 ^ 2) :
    k.Prime ∨ ∃ p ∈ candidatePrimeIndicesBelow6144, p ∣ k := by
  by_cases hprime : k.Prime
  · exact Or.inl hprime
  have hminPrime : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hminDvd := Nat.minFac_dvd k
  rcases prime_index_eq_three_or_candidate_or_ge_6144 hZ hP E hm4 hminPrime
      (hminDvd.trans hkd) with h3 | hcand | hlarge
  · exact (hk3 (h3 ▸ hminDvd)).elim
  · exact Or.inr ⟨k.minFac, hcand, hminDvd⟩
  · have hpos : 0 < k := by omega
    exact (not_le_of_gt hlt
      ((Nat.pow_le_pow_left hlarge 2).trans (Nat.minFac_sq_le_self hpos hprime))).elim

/-- The same restriction on half the valuation when the valuation is coprime to 3. -/
theorem half_valuation_is_prime_or_has_candidate {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : ¬ 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 2 * 6144 ^ 2) :
    (padicValNat 2 n / 2).Prime ∨ ∃ p ∈ candidatePrimeIndicesBelow6144, p ∣ padicValNat 2 n / 2 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hk3 : ¬ 3 ∣ padicValNat 2 n / 2 := by
    rintro ⟨j, hj⟩
    exact h3 ⟨2 * j, by omega⟩
  norm_num at hlt
  exact divisor_is_prime_or_has_candidate hZ hP E h4 (by omega) (dvd_refl _) hk3
    (by norm_num; omega)

end OMA.Erdos1052H2HalfPrimeBelow6144Square
