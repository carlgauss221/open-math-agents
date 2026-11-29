import Erdos1052H2Z53Complete524287RequiredSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

open private ratio leafExceptions core_subset from Erdos1052H2Z53Without6781
open private short_cofactor_shape from Erdos1052H2Z53Complete524287Sources
open private complete_core_cofactor_form from Erdos1052H2Z53Complete8191Suppliers

private theorem no_small_source_1438207 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 212)
    (hp : (1438207 * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 709) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp

/-- A simple source of 1438207 in the complete 8191 core is at least 304899883. -/
theorem supplier_1438207_ge_304899883_with_three_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h1438207 : 1438207 ∈ P)
    (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : 304899883 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hklim : k < 212 := by omega
  obtain ⟨i, j, hi0, hi, hj, hform⟩ := short_cofactor_shape hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 h1438207 hp (by decide) hk (hklim.trans (by decide))
  have hEq : p = 1438207 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact no_small_source_1438207 hi0 hi hj (hform ▸ hklim) (hEq ▸ (hP p hp).1)


set_option maxHeartbeats 2500000 in
private theorem small_source_16381_cofactor {i j a b c : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b * 3391 ^ c < 2048)
    (hp : (16381 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b * 3391 ^ c) - 1).Prime) :
    16381 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b * 3391 ^ c) - 1 = 3472771 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 181) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 113) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 233) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

/-- With three dividing the half valuation, the only small simple source of 16381 is 3472771. -/
theorem supplier_16381_cases_with_three_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P)
    (hp : p ∈ P) (hd : 16381 ∣ p + 1) :
    p = 3472771 ∨ 33548287 ≤ p := by
  by_cases hfar : 33548287 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 2048 := by omega
  have hlo := Nat.le_of_dvd (Nat.succ_pos p) (show 16381 ∣ p + 1 from ⟨k, hk⟩)
  have hbig : 421 < p := by omega
  obtain ⟨hi0, hi, hj, _, hb, hc, ht, _, _, hform⟩ :=
    complete_core_cofactor_form hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
      (hP 16381 h16381).1 (by decide) (by decide) hk (hlim.trans (by decide))
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left 16381) h3
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, pow_zero, mul_one] at hform
  have hEq : p = 16381 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421 * 3391 ^ k.factorization 3391) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact hEq.trans (small_source_16381_cofactor hi0 hi hj hb hc ht (hform ▸ hlim) (hEq ▸ (hP p hp).1))

private inductive MissingExtension
  | source430783
  | leaf1438207
  | source1724413
  | source1736191
  | source3472771
  deriving DecidableEq

private def source430783Weight : ℚ := (430784 / 430783) * ratio 5088839578

private def source127Weight (missing : MissingExtension) : ℚ :=
  (128 / 127) * (if missing = .source430783 then ratio 1500123 else source430783Weight)

private def source1724413Weight : ℚ := (1724414 / 1724413) * ratio 1462302223

private def source862207Weight (missing : MissingExtension) : ℚ :=
  (862208 / 862207) * (if missing = .source1724413 then ratio 219000577 else source1724413Weight)

private def source421Weight (missing : MissingExtension) : ℚ :=
  (422 / 421) * source862207Weight missing

private def source1736191Weight : ℚ := (1736192 / 1736191) * ratio 222232447

private def source3391Weight (missing : MissingExtension) : ℚ :=
  (3392 / 3391) * (if missing = .source1736191 then ratio 19050637 else source1736191Weight)

private def source1048573Weight : ℚ := (1048574 / 1048573) * ratio 2147477503

private def leaf1438207Weight (missing : MissingExtension) : ℚ :=
  if missing = .leaf1438207 then 1 else (1438208 / 1438207) * ratio 304899883

private def source16381Weight (missing : MissingExtension) : ℚ :=
  (16382 / 16381) * ratio (if missing = .source3472771 then 33548287 else 3472771)

private def presentWeight (missing : MissingExtension) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then 6 / 5 else
  if p = 7 then (8 / 7) * (14 / 13) else
  if p = 13 then 14 / 13 else
  if p = 31 then 1 else
  if p = 127 then source127Weight missing else
  if p = 211 then (212 / 211) * source421Weight missing else
  if p = 421 then source421Weight missing else
  if p = 3391 then source3391Weight missing else
  if p = 8191 then (8192 / 8191) * source16381Weight missing else
  if p = 13567 then (13568 / 13567) * ratio 46019263 else
  if p = 16381 then source16381Weight missing else
  if p = 131071 then 1 else
  if p = 430783 then source430783Weight else
  if p = 524287 then (524288 / 524287) * source1048573Weight else
  if p = 862207 then source862207Weight missing else
  if p = 1048573 then source1048573Weight else
  if p = 1438207 then leaf1438207Weight missing else
  if p = 1724413 then source1724413Weight else
  if p = 1736191 then source1736191Weight else ratio p

set_option maxHeartbeats 1750000 in
private theorem presentWeight_bounds (missing : MissingExtension) {p : ℕ}
    (hp : 2 ≤ p) (hn31 : p ≠ 31) (hn131071 : p ≠ 131071)
    (h143 : missing = .leaf1438207 → p ≠ 1438207) :
    1 + 1 / (p : ℚ) ≤ presentWeight missing p ∧ presentWeight missing p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h5 : p = 5
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h7 : p = 7
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h13 : p = 13
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h31 : p = 31
  · exact (hn31 h31).elim
  by_cases h127 : p = 127
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h211 : p = 211
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h421 : p = 421
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h3391 : p = 3391
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h8191 : p = 8191
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h13567 : p = 13567
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h16381 : p = 16381
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h131071 : p = 131071
  · exact (hn131071 h131071).elim
  by_cases h430783 : p = 430783
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h524287 : p = 524287
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h862207 : p = 862207
  · subst p; cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
    source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
    source1048573Weight, leaf1438207Weight, source16381Weight] <;> simp <;> norm_num
  by_cases h1048573 : p = 1048573
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h1438207 : p = 1438207
  · subst p
    by_cases hMissing : missing = .leaf1438207
    · exact (h143 hMissing rfl).elim
    · norm_num [presentWeight, leaf1438207Weight, ratio, hMissing]
  by_cases h1724413 : p = 1724413
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  by_cases h1736191 : p = 1736191
  · subst p; norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
    source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
    leaf1438207Weight, source16381Weight]
  simp only [presentWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071,
    if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207, if_neg h1724413,
    if_neg h1736191]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem present_mersenne_weights (missing : MissingExtension) :
    ∀ p ∈ mersenneExceptions, 1 ≤ presentWeight missing p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases missing <;> norm_num [presentWeight,
    ratio, source430783Weight, source127Weight, source1724413Weight, source862207Weight, source421Weight,
    source1736191Weight, source3391Weight, source1048573Weight, leaf1438207Weight,
    source16381Weight] <;> simp <;> norm_num

private theorem present_leaf_weights (missing : MissingExtension) :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ presentWeight missing p := by
  intro p hp
  simp only [refinedLeafExceptions, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases missing <;> norm_num [presentWeight,
    ratio, source430783Weight, source127Weight, source1724413Weight, source862207Weight, source421Weight,
    source1736191Weight, source3391Weight, source1048573Weight, leaf1438207Weight,
    source16381Weight] <;> simp <;> norm_num

private theorem present_products_lt_two (missing : MissingExtension) :
    (1 + 1 / (2 : ℚ) ^ 30) * (((1 + 53 ^ 5 : ℕ) : ℚ) / ((53 ^ 5 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, presentWeight missing p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, presentWeight missing p) * refinedLeafTail)) < 2 := by
  cases missing <;> norm_num [mersenneExceptions, refinedLeafExceptions, leafExceptions,
    Finset.prod_insert, presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
      source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
      leaf1438207Weight, source16381Weight, refinedLeafTail] <;> simp <;> norm_num

set_option maxHeartbeats 4000000 in
private theorem present_1048573_balance_impossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) (missing : MissingExtension)
    (hn430783 : missing = .source430783 → 430783 ∉ P)
    (hn1438207 : missing = .leaf1438207 → 1438207 ∉ P)
    (hn1724413 : missing = .source1724413 → 1724413 ∉ P)
    (hn1736191 : missing = .source1736191 → 1736191 ∉ P)
    (hn3472771 : missing = .source3472771 → 3472771 ∉ P) : False := by
  classical
  have h862207P := mem_862207_of_complete_524287 hP hzP E hm4 hm (by omega) h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P
  have he3 : 3 ≤ e := by omega
  have hm30 : 30 ≤ m := by
    obtain ⟨k, hk⟩ := h3div
    clear * - hm hm4 hk
    omega
  have hforbid := forbidden_extensions hP hzP E hm4 hm he3 h127P h421P h3391P h8191P h13567P h16381P
  have hn131071 : 131071 ∉ P := fun hp => hforbid.2.2.2 ⟨hp, h524287P⟩
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 14337 ≤ (31 : ℕ))
      ((cutoffs_8191 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P).2.1 h13567P 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ presentWeight missing p ∧ presentWeight missing p ≤ ratio p :=
    fun p hp => presentWeight_bounds missing (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn131071 (h ▸ hp))
      (fun hm heq => hn1438207 hm (heq ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      presentWeight missing c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * presentWeight missing p ≤ presentWeight missing c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [presentWeight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [presentWeight]
    by_cases h13 : c = 13
    · subst c
      exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3div).elim
    by_cases h127 : c = 127
    · subst c
      have hs := supplier_127_cases_with_13567_16381_and_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P h16381P hp hd
      by_cases hMissing : missing = .source430783
      · have hfar := hs.resolve_left (fun h => hn430783 hMissing (h ▸ hp))
        exact far_step (c := 127) (N := 1500123) (by decide) hfar hwp
          (by norm_num [presentWeight, source127Weight, ratio, hMissing])
      · rcases hs with rfl | hfar
        · norm_num [presentWeight, source127Weight, hMissing]
        · exact far_step (c := 127) (N := 1500123) (by decide) hfar hwp
            (by norm_num [presentWeight, source127Weight, source430783Weight, ratio, hMissing])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
        source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
        source1048573Weight, leaf1438207Weight, source16381Weight]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 862207 h862207P hd (by decide)]
      cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
        source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
        source1048573Weight, leaf1438207Weight, source16381Weight]
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
        source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
        source1048573Weight, leaf1438207Weight, source16381Weight]
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (by norm_num) (by decide) (by decide) p hp 1048573 h1048573P hd (by decide)]
      cases missing <;> norm_num [presentWeight, ratio, source430783Weight, source127Weight,
        source1724413Weight, source862207Weight, source421Weight, source1736191Weight, source3391Weight,
        source1048573Weight, leaf1438207Weight, source16381Weight]
    by_cases h862207 : c = 862207
    · subst c
      have hs := supplier_862207_cases_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      by_cases hMissing : missing = .source1724413
      · have hfar := hs.resolve_left (fun h => hn1724413 hMissing (h ▸ hp))
        exact far_step (c := 862207) (N := 219000577) (by decide) hfar hwp
          (by norm_num [presentWeight, source862207Weight, ratio, hMissing])
      · rcases hs with rfl | hfar
        · norm_num [presentWeight, source862207Weight, hMissing]
        · exact far_step (c := 862207) (N := 219000577) (by decide) hfar hwp
            (by norm_num [presentWeight, source862207Weight, source1724413Weight, ratio, hMissing])
    by_cases h3391 : c = 3391
    · subst c
      rcases supplier_3391_cases_with_13567_16381_and_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P h16381P hp hd with rfl | rfl | hfar
      · by_cases hMissing : missing = .source1736191
        · exact (hn1736191 hMissing hp).elim
        · norm_num [presentWeight, source3391Weight, hMissing]
      · exact ((by decide : ¬ 3391 ≤ (421 : ℕ))
          (hmin 421 (by norm_num) (by decide) (by decide) (by decide))).elim
      · exact far_step (c := 3391) (N := 19050637) (by decide) hfar hwp
          (by cases missing <;> norm_num [presentWeight, source3391Weight, source1736191Weight, ratio] <;> simp <;> norm_num)
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_ge_46019263_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hp hd
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
          source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
          leaf1438207Weight, source16381Weight])
    by_cases h16381 : c = 16381
    · subst c
      have hs := supplier_16381_cases_with_three_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      by_cases hMissing : missing = .source3472771
      · have hfar := hs.resolve_left (fun h => hn3472771 hMissing (h ▸ hp))
        exact far_step (c := 16381) (N := 33548287) (by decide) hfar hwp
          (by norm_num [presentWeight, source16381Weight, ratio, hMissing])
      · have hfar : 3472771 ≤ p := by rcases hs with h | h <;> omega
        exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
          (by norm_num [presentWeight, source16381Weight, ratio, hMissing])
    by_cases h430783 : c = 430783
    · subst c
      have hfar := supplier_430783_ge_5088839578_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 430783) (N := 5088839578) (by decide) hfar hwp
        (by norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
          source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
          leaf1438207Weight, source16381Weight])
    by_cases h1048573 : c = 1048573
    · subst c
      have hfar := supplier_1048573_ge_2147477503_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1048573) (N := 2147477503) (by decide) hfar hwp
        (by norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
          source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
          leaf1438207Weight, source16381Weight])
    by_cases h1438207 : c = 1438207
    · subst c
      have hMissing : missing ≠ .leaf1438207 := fun hn => hn1438207 hn hc
      have hfar := supplier_1438207_ge_304899883_with_three_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1438207) (N := 304899883) (by decide) hfar hwp
        (by norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
          source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
          leaf1438207Weight, source16381Weight, hMissing])
    by_cases h1724413 : c = 1724413
    · subst c
      have hfar := supplier_1724413_ge_1462302223_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1724413) (N := 1462302223) (by decide) hfar hwp
        (by norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
          source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
          leaf1438207Weight, source16381Weight])
    by_cases h1736191 : c = 1736191
    · subst c
      have hfar := supplier_1736191_ge_222232447_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1736191) (N := 222232447) (by decide) hfar hwp
        (by norm_num [presentWeight, ratio, source430783Weight, source127Weight, source1724413Weight,
          source862207Weight, source421Weight, source1736191Weight, source3391Weight, source1048573Weight,
          leaf1438207Weight, source16381Weight])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    exact (hne (by simp only [presentWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
      if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381,
      if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207,
      if_neg h1724413, if_neg h1736191])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (presentWeight missing) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ presentWeight missing x ∧ presentWeight missing x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, presentWeight missing p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, presentWeight missing p) * refinedLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), presentWeight missing x ≤ C := by
    apply mersenne_product_sharp (presentWeight missing)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact present_mersenne_weights missing
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), presentWeight missing x ≤ D := by
    apply refined_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact present_leaf_weights missing
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (present_mersenne_weights missing p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (present_leaf_weights missing p hp))
    (by norm_num [refinedLeafTail])
  have hX : ∏ x ∈ L, presentWeight missing x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm30 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) (present_products_lt_two missing)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


/-- With 1048573 present, the complete 8191 and 524287 core also requires
430783, 1438207, 1724413, 1736191 and 3472771. -/
theorem mem_required_sources_of_complete_8191_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) :
    430783 ∈ P ∧ 1438207 ∈ P ∧ 1724413 ∈ P ∧ 1736191 ∈ P ∧ 3472771 ∈ P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hn
    exact present_1048573_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P .source430783
      (fun _ => hn) (fun heq => nomatch heq) (fun heq => nomatch heq) (fun heq => nomatch heq) (fun heq => nomatch heq)
  · by_contra hn
    exact present_1048573_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P .leaf1438207
      (fun heq => nomatch heq) (fun _ => hn) (fun heq => nomatch heq) (fun heq => nomatch heq) (fun heq => nomatch heq)
  · by_contra hn
    exact present_1048573_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P .source1724413
      (fun heq => nomatch heq) (fun heq => nomatch heq) (fun _ => hn) (fun heq => nomatch heq) (fun heq => nomatch heq)

  · by_contra hn
    exact present_1048573_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P .source1736191
      (fun heq => nomatch heq) (fun heq => nomatch heq) (fun heq => nomatch heq) (fun _ => hn) (fun heq => nomatch heq)

  · by_contra hn
    exact present_1048573_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P .source3472771
      (fun heq => nomatch heq) (fun heq => nomatch heq) (fun heq => nomatch heq)
      (fun heq => nomatch heq) (fun _ => hn)

/-- The simple primes beyond the enlarged core with 1048573 are all at least 4471855. -/
theorem additional_prime_ge_4471855_of_complete_8191_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) :
    ∀ p ∈ P, p ∉ insert 3472771 (insert 1736191 (insert 1724413 (insert 1438207 (insert 430783 (insert 862207
      (insert 1048573 (insert 524287 (insert 13567 (insert 16381 core8191))))))))) →
      4471855 ≤ p := by
  obtain ⟨h430783P, h1438207P, h1724413P, h1736191P, h3472771P⟩ :=
    mem_required_sources_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  have h862207P := mem_862207_of_complete_524287 hP hzP E hm4 hm (by omega) h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P
  have hC := Finset.insert_subset h3472771P (Finset.insert_subset h1736191P (Finset.insert_subset h1724413P (Finset.insert_subset h1438207P
    (Finset.insert_subset h430783P (Finset.insert_subset h862207P
      (Finset.insert_subset h1048573P (Finset.insert_subset h524287P
        (Finset.insert_subset h13567P (Finset.insert_subset h16381P
          (core_subset hP hzP E hm4 hm (by omega) h127P h421P h3391P h8191P))))))))))
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 4471854) hP (by norm_num) E hC
    (by norm_num [core8191, Finset.prod_insert]) p hp hn)

end OMA.Erdos1052Z53With421.Branch8191
