import Erdos1052H2Z53Complete8191Suppliers
import Erdos1052H2Z53MersenneSuppliersWith16381
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)

open private complete_core_cofactor_form twice_prime_le_of_dvd from Erdos1052H2Z53Complete8191Suppliers
open private not_dvd_even_pow_add_one_of_three_mod_four from Erdos1052H2Z53MersenneSuppliersWith16381

private theorem short_cofactor_shape {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (hq : q ∈ P) (hp : p ∈ P) (hqBig : 422 < q)
    (hk : p + 1 = q * k) (hlim : k < 254) :
    ∃ i j, 1 ≤ i ∧ i ≤ 13 ∧ j ≤ 2 ∧ k = 2 ^ i * 53 ^ j := by
  have hg := Nat.le_of_dvd (Nat.succ_pos p) (show q ∣ p + 1 from ⟨k, hk⟩)
  have hbig : 421 < p := by clear * - hg hqBig; omega
  have hq53 : q ≠ 53 := fun h => hzP (h ▸ hq)
  have hk0 : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.mul_zero] at hk
    exact Nat.succ_ne_zero p hk
  obtain ⟨hi0, hi, hj, _, _, _, _, hk2, _, hform⟩ := complete_core_cofactor_form
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
    (hP q hq).1 (hP q hq).2 hq53 hk (hlim.trans (by decide))
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left q) h3
  have discard {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrBig : 254 ≤ 2 * r) : ¬ r ∣ k := fun h =>
    (Nat.not_le.mpr hlim) (hrBig.trans (twice_prime_le_of_dvd hr hr2 hk0 hk2 h))
  have hn127 := discard (r := 127) (by norm_num) (by decide) (by decide)
  have hn421 := discard (r := 421) (by norm_num) (by decide) (by decide)
  have hn3391 := discard (r := 3391) (by norm_num) (by decide) (by decide)
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, Nat.factorization_eq_zero_of_not_dvd hn127,
    Nat.factorization_eq_zero_of_not_dvd hn421, Nat.factorization_eq_zero_of_not_dvd hn3391, pow_zero,
    mul_one] at hform
  exact ⟨_, _, hi0, hi, hj, hform⟩

private theorem short_cofactor_1736191_table {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 128)
    (hp : (1736191 * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

private theorem short_cofactor_862207_table {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 254)
    (hp : (862207 * (2 ^ i * 53 ^ j) - 1).Prime) : 862207 * (2 ^ i * 53 ^ j) - 1 = 1724413 := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 89) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim

/-- In the complete core, a simple source of 1736191 is at least 222232447
if 3 divides the half valuation. -/
theorem supplier_1736191_ge_222232447_with_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h1736191 : 1736191 ∈ P) (hp : p ∈ P) (hd : 1736191 ∣ p + 1) :
    222232447 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 128 := by clear * - hk hsmall; omega
  obtain ⟨i, j, hi0, hi, hj, hform⟩ := short_cofactor_shape hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 h1736191 hp (by decide) hk (hlim.trans (by decide))
  have hpEq : p = 1736191 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact short_cofactor_1736191_table hi0 hi hj (hform ▸ hlim) (hpEq ▸ (hP p hp).1)

/-- In the complete core, under the same valuation hypothesis, the only
simple source of 862207 below 219000577 is 1724413. -/
theorem supplier_862207_cases_with_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h862207 : 862207 ∈ P) (hp : p ∈ P) (hd : 862207 ∣ p + 1) :
    p = 1724413 ∨ 219000577 ≤ p := by
  by_cases hfar : 219000577 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hsmall : p < 219000577 := Nat.lt_of_not_ge hfar
  have hlim : k < 254 := by clear * - hk hsmall; omega
  obtain ⟨i, j, hi0, hi, hj, hform⟩ := short_cofactor_shape hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 h862207 hp (by decide) hk hlim
  have hpEq : p = 862207 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  rw [hpEq]
  exact short_cofactor_862207_table hi0 hi hj (hform ▸ hlim) (hpEq ▸ (hP p hp).1)

/-- For even e, the source of 1736191 is simple and unique. -/
theorem simple_supplier_of_1736191_with_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (he2 : e % 2 = 0) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h1736191 : 1736191 ∈ P) :
    ∃! p, p ∈ P ∧ 1736191 ∣ p + 1 ∧ 222232447 ≤ p := by
  have hq := (hP 1736191 h1736191).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h1736191 (by decide)
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) (by omega))
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) he2)
  exact ⟨p, ⟨hp, hd, supplier_1736191_ge_222232447_with_three hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 h1736191 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

/-- For even e, the source of 862207 is simple and unique. -/
theorem simple_supplier_of_862207_with_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (he2 : e % 2 = 0) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h862207 : 862207 ∈ P) :
    ∃! p, p ∈ P ∧ 862207 ∣ p + 1 ∧ (p = 1724413 ∨ 219000577 ≤ p) := by
  have hq := (hP 862207 h862207).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h862207 (by decide)
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) (by omega))
    (not_dvd_even_pow_add_one_of_three_mod_four hq (by decide) he2)
  exact ⟨p, ⟨hp, hd, supplier_862207_cases_with_three hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 h862207 hp hd⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch8191
