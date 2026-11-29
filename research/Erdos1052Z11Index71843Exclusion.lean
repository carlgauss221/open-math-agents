import Erdos1052H2IndexRefinement6144
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Index71843Exclusion

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private squarePower squarePower_modEq prime_of_lucas_list from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime_71843 : (71843 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 17) (by decide)
    [2, 17, 2113] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem prime_47395689217 : (47395689217 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 5) (fuel := 36) (by decide)
    [2, 2, 2, 2, 2, 2, 2, 2, 3, 859, 71843] (by decide) _ (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_71843 | norm_num

private theorem root_divides : 47395689217 ∣ 4 ^ (71843 : ℕ) + 1 := by
  have h := (squarePower_modEq 47395689217 4 17 71843 (by decide)).symm.add_right 1
  have hzero : (squarePower 47395689217 4 17 71843 + 1) % 47395689217 = 0 := by decide
  exact Nat.modEq_zero_iff_dvd.mp (h.trans (by simpa [Nat.ModEq] using hzero))

/-- The binary factor of index 71843 forces the simple chain ending at 41.
Its successor would supply an additional factor of three. -/
theorem index_71843_not_dvd_half {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ¬ 71843 ∣ m / 2 := by
  intro hd
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : (11 : ℕ).Prime)).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, _, _, _, _, _, _⟩ := facts hP hK E
  obtain ⟨_, _, _, sourceThree⟩ := setup5 hP (by norm_num) (by decide) E hm4
  have hRoot : 47395689217 ∈ P :=
    F2 47395689217 prime_47395689217 (by decide) (by decide)
      (root_divides.trans (pow_add_one_dvd_of_dvd_half hm4 hd))
  have hMid : 32143 ∈ P :=
    F1 32143 (by norm_num) (by decide) (by decide) 47395689217 hRoot (by decide)
  have h41 : 41 ∈ P :=
    F1 41 (by norm_num) (by decide) (by decide) 32143 hMid (by decide)
  exact (by decide : (41 : ℕ) ≠ 5) (sourceThree 41 h41 (by decide))

/-- The index exclusion on the binary valuation of a unitary-perfect integer. -/
theorem index_71843_not_dvd_valuation_half {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) : ¬ 71843 ∣ padicValNat 2 n / 2 := by
  obtain ⟨h11, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hp : (11 : ℕ).Prime := by norm_num
  have hpP := Nat.mem_primeFactors.mpr ⟨hp, h11, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hpP (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact index_71843_not_dvd_half hP E hm4

end OMA.Erdos1052Z11Index71843Exclusion
