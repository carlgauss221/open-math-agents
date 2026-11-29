import Erdos1052H2ThreeDivisibilityIndex20480
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2Index61041SourceCollision

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052H2ThreeDivisibilityIndex20480 (valuation_choices_below_122880_of_three_dvd)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates
open private pow_add_one_dvd_of_dvd_half from Erdos1052H2IndexRefinement6144

private theorem divisor_at_61041 {q : ℕ}
    (h : (squarePower q 4 16 61041 + 1) % q = 0) : q ∣ 4 ^ 61041 + 1 := by
  have hm := (squarePower_modEq q 4 16 61041 (by decide)).symm.add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (hm.trans (by simpa [Nat.ModEq] using h))

/-- The index 61041 would force two distinct simple sources of seven. -/
theorem index_61041_not_dvd_half {m e z : ℕ} {P : Finset ℕ}
    (hZ : z = 23 ∨ z = 41 ∨ z = 53) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : ¬ 61041 ∣ m / 2 := by
  intro hD
  have hz : z.Prime := by rcases hZ with rfl | rfl | rfl <;> norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, F3, _, _, _, _, _⟩ := facts hP hK E
  have hg := pow_add_one_dvd_of_dvd_half hm4 hD
  have h13 : 13 ∈ P :=
    F2 13 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      ((divisor_at_61041 (q := 13) (by decide)).trans hg)
  have h732493 : 732493 ∈ P :=
    F2 732493 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
      ((divisor_at_61041 (q := 732493) (by decide)).trans hg)
  have same := F3 7 (by norm_num) (by decide) (by rcases hZ with rfl | rfl | rfl <;> decide)
    13 h13 732493 h732493 (by decide) (by decide)
  exact (by decide : (13 : ℕ) ≠ 732493) same

/-- On a unitary-perfect integer, the obstruction removes 122082 from the valuation list. -/
theorem valuation_choices_below_122880_of_three_dvd {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n) (h3 : 3 ∣ padicValNat 2 n)
    (hlt : padicValNat 2 n < 122880) :
    padicValNat 2 n ∈ ([77874, 83238, 106962, 120306] : List ℕ) := by
  have hc := Erdos1052H2ThreeDivisibilityIndex20480.valuation_choices_below_122880_of_three_dvd h hZ hS h4 hm h3 hlt
  have hn : padicValNat 2 n ≠ 122082 := by
    intro he
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
    obtain ⟨hz, hz2, _⟩ := (hS z).mpr rfl
    have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
    obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    exact index_61041_not_dvd_half hZ hP E h4 ⟨1, by omega⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
  tauto

end OMA.Erdos1052H2Index61041SourceCollision
