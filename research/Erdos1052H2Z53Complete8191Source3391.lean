import Erdos1052H2Z53Complete8191Suppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)

open private complete_core_cofactor_form from Erdos1052H2Z53Complete8191Suppliers

private theorem supplier_table_3391 {i j b c : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c < 5618)
    (hlo : 1736191 ≤ 3391 * (2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c) - 1)
    (hp : (3391 * (2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c) - 1).Prime) :
    3391 * (2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c) - 1 = 1736191 ∨
      3391 * (2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c) - 1 = 2855221 := by
  interval_cases i <;> interval_cases j <;> interval_cases b <;> interval_cases c
  all_goals norm_num at hlim
  all_goals norm_num at hlo
  · exact Or.inr rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 67) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact Or.inl rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 47) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

/-- Two small sources of 3391 remain with 13567, 16381 and 3 dividing the half valuation. -/
theorem supplier_3391_cases_with_13567_16381_and_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) (hp : p ∈ P) (hd : 3391 ∣ p + 1) :
    p = 1736191 ∨ p = 2855221 ∨ 19050637 ≤ p := by
  by_cases hfar : 19050637 ≤ p
  · exact Or.inr (Or.inr hfar)
  have hn27127 := (forbidden_extensions hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 h16381).1
  have hlo := (supplier_3391_eq_or_ge_1736191 hP hzP E hm4 hm he h127 h421 h3391 h8191
    hp hd).resolve_left (fun h => hn27127 (h ▸ hp))
  have hbig : 421 < p := by omega
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 5618 := by clear * - hk hfar; omega
  obtain ⟨hi0, hi, hj, _, hb, hc, _, _, hn3391, hform⟩ := complete_core_cofactor_form
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
    (by norm_num : Nat.Prime 3391) (by decide) (by decide) hk (hlim.trans (by decide))
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left 3391) h3
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, Nat.factorization_eq_zero_of_not_dvd hn3391,
    pow_zero, mul_one] at hform
  have hpEq : p = 3391 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
    127 ^ k.factorization 127 * 421 ^ k.factorization 421) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpr hlo ⊢
  exact (supplier_table_3391 hi0 hi hj hb hc hlim hlo hpr).elim Or.inl (fun h => Or.inr (Or.inl h))

end OMA.Erdos1052Z53With421.Branch8191
