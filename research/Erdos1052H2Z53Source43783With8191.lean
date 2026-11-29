import Erdos1052H2Z53Without6781
import Erdos1052H2Z53Source53887
import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supply_of_balance)
open private small_multiplier_shape not_prime_of_factor from Erdos1052H2Z53Without6781

private theorem source_43783_below_36865285_table {i j b : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ 9) (hj : j ≤ 1) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ b < 842)
    (hp : (43783 * (2 ^ i * 53 ^ j * 127 ^ b) - 1).Prime) :
    43783 * (2 ^ i * 53 ^ j * 127 ^ b) - 1 = 5604223 := by
  interval_cases i <;> interval_cases j <;> interval_cases b
  all_goals norm_num at hlim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 41) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 41) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim

set_option maxHeartbeats 2000000 in
/-- If 43783 is present, its only possible simple supplier below 36865285 is 5604223. -/
theorem supplier_43783_eq_or_ge_36865285_of_mem_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 43783 ∣ p + 1) :
    p = 5604223 ∨ 36865285 ≤ p := by
  by_cases hlarge : 36865285 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 842 := by clear * - hlarge hk; omega
  obtain ⟨i, j, a, b, hi1, hi, hj, ha, hb, rfl⟩ :=
    small_multiplier_shape hP hzP E hm4 hm he h127 h421 h3391 h8191 hp
      (by decide) (by decide) hk hlim
  have ha0 : a = 0 := by
    by_contra hn
    have ha1 : a = 1 := by omega
    have h13 : 13 ∣ p + 1 := by
      rw [hk, ha1, pow_one]
      simpa only [Nat.mul_assoc] using
        ((Nat.dvd_mul_right 13 (127 ^ b)).mul_left (2 ^ i * 53 ^ j)).mul_left 43783
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
      fun c hc hcD => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcD))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have hEq := F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783 h13 (by decide)
    have hd : 43783 ∣ p + 1 := ⟨_, hk⟩
    rw [hEq] at hd
    exact (by decide : ¬ 43783 ∣ (43783 : ℕ) + 1) hd
  simp only [ha0, pow_zero, mul_one] at hk hlim
  have hpEq : p = 43783 * (2 ^ i * 53 ^ j * 127 ^ b) - 1 := by omega
  have hPr := (hP p hp).1
  rw [hpEq] at hPr ⊢
  exact source_43783_below_36865285_table hi1 hi hj hb hlim hPr

private theorem not_dvd_even_power_add_one {q a k : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) (hk : k % 2 = 0) : ¬ q ∣ a ^ k + 1 := by
  intro hd
  let hPrime : Fact q.Prime := ⟨hq⟩
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) q).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod q) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  let u : ZMod q := (a : ZMod q) ^ (k / 2)
  have hsq : u ^ 2 = -1 := by
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm, show 2 * (k / 2) = k by omega]
    exact hneg
  have hn : u ≠ 0 := by
    intro hu
    simp [hu] at hsq
  let t := (q - 1) / 2
  have ht : 2 * t = q - 1 := by dsimp [t]; omega
  have hodd : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have hfull : u ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hn
  have hhalf : (u ^ 2) ^ t = 1 := by rw [← pow_mul, ht]; exact hfull
  rw [hsq, hodd.neg_one_pow] at hhalf
  have htwo : ((2 : ℕ) : ZMod q) = 0 := calc
    ((2 : ℕ) : ZMod q) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [hhalf]
    _ = 0 := neg_add_cancel _
  exact (not_le_of_gt (show 2 < q by omega)) (Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 q).mp htwo))

/-- In the large 8191 branch, 43783 has exactly one simple supplier for even e. -/
theorem simple_supplier_of_43783_of_mem_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (he2 : e % 2 = 0)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h43783 : 43783 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 43783 ∣ p + 1 ∧ (p = 5604223 ∨ 36865285 ≤ p) := by
  have hq := (hP 43783 h43783).1
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E h43783 (by decide)
    (not_dvd_even_power_add_one hq (by decide) (by omega))
    (not_dvd_even_power_add_one hq (by decide) he2)
  refine ⟨p, ⟨hp, hd, supplier_43783_eq_or_ge_36865285_of_mem_8191 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h43783 hp hd⟩, ?_⟩
  exact fun r hr => hu r ⟨hr.1, hr.2.1⟩

end OMA.Erdos1052Z53With421.Branch8191
