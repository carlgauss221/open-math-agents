import Erdos1052Z11UniqueSource46137211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BinarySeedDvd

open scoped BigOperators
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

/-- The binary seed is coprime to both seed bases and so divides the simple product. -/
theorem binary_seed_dvd_simple_product {m e : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) : (2 ^ m + 1) ∣ ∏ p ∈ P, p := by
  have hTwo : Nat.Coprime (2 ^ m + 1) 2 := by
    apply Nat.coprime_two_right.mpr
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    refine ⟨2 ^ k, ?_⟩
    rw [hk, pow_succ, Nat.mul_comm (2 ^ k) 2]
  have hElevenPrime : Nat.Prime 11 := by decide
  have hNoEleven : ¬ 11 ∣ 2 ^ m + 1 :=
    no_even_seed_of_mod_four hElevenPrime (by decide) (by omega)
  have hEleven : Nat.Coprime (2 ^ m + 1) 11 :=
    (hElevenPrime.coprime_iff_not_dvd.mpr hNoEleven).symm
  have hCoprime : Nat.Coprime (2 ^ m + 1) (2 ^ (m + 1) * 11 ^ e) :=
    (hTwo.pow_right _).mul_right (hEleven.pow_right _)
  apply hCoprime.dvd_of_dvd_mul_left
  rw [← E, mul_assoc]
  exact dvd_mul_right _ _

end OMA.Erdos1052Z11BinarySeedDvd
