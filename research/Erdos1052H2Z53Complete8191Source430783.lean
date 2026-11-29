import Erdos1052H2Z53Complete8191Suppliers
import Erdos1052H2Z53MersenneSuppliersWith16381
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

open private complete_core_cofactor_form from Erdos1052H2Z53Complete8191Suppliers
open private not_dvd_even_pow_add_one_of_three_mod_four from Erdos1052H2Z53MersenneSuppliersWith16381

set_option maxHeartbeats 2500000 in
private theorem no_prime_430783_cofactor {i j c d : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (hc : c ≤ 1) (hd : d ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 421 ^ c * 3391 ^ d < 11813)
    (hp : (430783 * (2 ^ i * 53 ^ j * 421 ^ c * 3391 ^ d) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j <;> interval_cases c <;> interval_cases d
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 197) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 211) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3079) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp

/-- The prime 430783 already supplies 127. No second simple prime can
supply both 127 and 430783, so its simple source must have cofactor at least 11813. -/
theorem supplier_430783_ge_5088839578_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h430783 : 430783 ∈ P)
    (hp : p ∈ P) (hd : 430783 ∣ p + 1) :
    5088839578 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 11813 := by clear * - hk hsmall; omega
  have hlo := Nat.le_of_dvd (Nat.succ_pos p) (show 430783 ∣ p + 1 from ⟨k, hk⟩)
  have hbig : 421 < p := by clear * - hlo; omega
  obtain ⟨hi0, hi, hj, _, _, hc, hd, _, _, hform⟩ :=
    complete_core_cofactor_form hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
      (hP 430783 h430783).1 (by decide) (by decide) hk hlim
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left 430783) h3
  have hn127 : ¬ 127 ∣ k := by
    intro h
    have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) := fun r hr hd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have hpEq := F3 127 (by norm_num) (by decide) (by decide)
      p hp 430783 h430783 (hk.symm ▸ h.mul_left 430783) (by decide)
    rw [hpEq] at hk
    exact (by decide : ¬ 430783 ∣ 430783 + 1) ⟨k, hk⟩
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, Nat.factorization_eq_zero_of_not_dvd hn127,
    pow_zero, mul_one] at hform
  have hpEq : p = 430783 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      421 ^ k.factorization 421 * 3391 ^ k.factorization 3391) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact no_prime_430783_cofactor hi0 hi hj hc hd (hform ▸ hlim) (hpEq ▸ (hP p hp).1)

/-- For even e, the unique simple source of 430783 satisfies the enlarged cutoff. -/
theorem simple_supplier_of_430783_complete_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (he2 : e % 2 = 0) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h430783 : 430783 ∈ P) :
    ∃! p, p ∈ P ∧ 430783 ∣ p + 1 ∧ 5088839578 ≤ p := by
  have hq := (hP 430783 h430783).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h430783 (by decide)
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) (by omega))
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) he2)
  exact ⟨p, ⟨hp, hd, supplier_430783_ge_5088839578_complete_8191 hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 h430783 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch8191
