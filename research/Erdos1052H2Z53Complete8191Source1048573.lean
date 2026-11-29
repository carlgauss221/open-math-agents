import Erdos1052H2Z53Complete8191Suppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)

open private complete_core_cofactor_form from Erdos1052H2Z53Complete8191Suppliers

set_option maxHeartbeats 2500000 in
private theorem no_prime_1048573_cofactor {i j b c d : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c * 3391 ^ d < 2048)
    (hp : (1048573 * (2 ^ i * 53 ^ j * 127 ^ b * 421 ^ c * 3391 ^ d) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j <;> interval_cases b <;> interval_cases c <;> interval_cases d
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 131) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

/-- A simple source of 1048573 in the complete 8191 core has
cofactor at least 2048 when 3 divides the half valuation. -/
theorem supplier_1048573_ge_2147477503_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h1048573 : 1048573 ∈ P)
    (hp : p ∈ P) (hd : 1048573 ∣ p + 1) :
    2147477503 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 2048 := by clear * - hk hsmall; omega
  have hlo := Nat.le_of_dvd (Nat.succ_pos p) (show 1048573 ∣ p + 1 from ⟨k, hk⟩)
  have hbig : 421 < p := by clear * - hlo; omega
  obtain ⟨hi0, hi, hj, _, hb, hc, hd, _, _, hform⟩ :=
    complete_core_cofactor_form hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
      (hP 1048573 h1048573).1 (by decide) (by decide) hk (hlim.trans (by decide))
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left 1048573) h3
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, pow_zero, mul_one] at hform
  have hpEq : p = 1048573 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421 * 3391 ^ k.factorization 3391) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact no_prime_1048573_cofactor hi0 hi hj hb hc hd (hform ▸ hlim) (hpEq ▸ (hP p hp).1)

end OMA.Erdos1052Z53With421.Branch8191
