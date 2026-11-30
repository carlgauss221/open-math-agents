import Erdos1052Z11OutsideCountLowerBinary

namespace OMA.Erdos1052Z11OutsideCountLowerBinaryOneExtra

open scoped BigOperators
open OMA.Erdos1052Z11OutsideCountLowerBinary (binary_ge_core_add_card)

/-- An exterior prime congruent to three modulo four contributes an additional factor of two
beyond the one counted for each exterior prime. -/
theorem binary_ge_core_add_card_succ {m e a p : ℕ} {P C : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hCore : C ⊆ P)
    (hCoreD : 2 ^ a ∣ ∏ r ∈ C, (r + 1))
    (hp : p ∈ P \ C) (hpMod : p % 4 = 3) :
    a + (P \ C).card + 1 ≤ m := by
  obtain ⟨hpP, hpC⟩ := Finset.mem_sdiff.mp hp
  have hFour : (2 : ℕ) ^ 2 ∣ p + 1 := by
    change 4 ∣ p + 1
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hInsertD : 2 ^ (a + 2) ∣ ∏ r ∈ insert p C, (r + 1) := by
    rw [Finset.prod_insert hpC, Nat.add_comm a 2, pow_add]
    exact mul_dvd_mul hFour hCoreD
  have hBound := binary_ge_core_add_card hP E hm4 he4 (Finset.insert_subset hpP hCore) hInsertD
  have hCount : (P \ insert p C).card + 1 = (P \ C).card := by
    rw [Finset.sdiff_insert]
    exact Finset.card_erase_add_one hp
  omega

#print axioms binary_ge_core_add_card_succ

end OMA.Erdos1052Z11OutsideCountLowerBinaryOneExtra
