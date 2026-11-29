import Erdos1052H2Z53Complete8191With1048573
import Erdos1052H2Z53Complete8191DeeperSources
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
open private complete_core_cofactor_form from Erdos1052H2Z53Complete8191Suppliers
open private short_cofactor_shape from Erdos1052H2Z53Complete524287Sources
open private source430783Weight source1724413Weight source1736191Weight source1048573Weight
  from Erdos1052H2Z53Complete8191With1048573

set_option maxHeartbeats 2000000 in
private theorem source_13567_table {i j a b c : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b * 3391 ^ c < 11813)
    (hp : (13567 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b * 3391 ^ c) - 1).Prime) :
    13567 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b * 3391 ^ c) - 1 = 46019263 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals norm_num at hlim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 43) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 83) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 2267) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 691) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 191) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 331) (by decide) (by decide) (by decide) hp).elim

/-- With three dividing the half valuation, 46019263 is the only simple source of
13567 below 160266970. -/
theorem supplier_13567_cases_with_three_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (hp : p ∈ P) (hd : 13567 ∣ p + 1) :
    p = 46019263 ∨ 160266970 ≤ p := by
  by_cases hfar : 160266970 ≤ p
  · exact Or.inr hfar
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 11813 := by omega
  have hlo := Nat.le_of_dvd (Nat.succ_pos p) (show 13567 ∣ p + 1 from ⟨k, hk⟩)
  have hbig : 421 < p := by omega
  obtain ⟨hi0, hi, hj, _, hb, hc, ht, _, _, hform⟩ :=
    complete_core_cofactor_form hP hzP E hm4 hm he h127 h421 h3391 h8191 h13567 hp hbig
      (hP 13567 h13567).1 (by decide) (by decide) hk hlim
  have hn13 : ¬ 13 ∣ k := fun h =>
    three_not_dvd_half_of_supplier_13 hP E hm4 hp (hk.symm ▸ h.mul_left 13567) h3
  simp only [Nat.factorization_eq_zero_of_not_dvd hn13, pow_zero, mul_one] at hform
  have hEq : p = 13567 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421 * 3391 ^ k.factorization 3391) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  exact hEq.trans (source_13567_table hi0 hi hj hb hc ht (hform ▸ hlim) (hEq ▸ (hP p hp).1))

private theorem no_small_source_92045311 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 128)
    (hp : (92045311 * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 727) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp

/-- In the complete 8191 core, every simple source of 92045311 is at least 11781799807. -/
theorem supplier_92045311_ge_11781799807_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (hq : 92045311 ∈ P) (hp : p ∈ P) (hd : 92045311 ∣ p + 1) :
    11781799807 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 128 := by omega
  obtain ⟨i, j, hi0, hi, hj, hform⟩ := short_cofactor_shape hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 hq hp (by decide) hk (hlim.trans_le (by decide : 128 ≤ 254))
  have hEq : p = 92045311 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact no_small_source_92045311 hi0 hi hj (hform ▸ hlim) (hEq ▸ (hP p hp).1)

private theorem no_small_source_152450047 {i j : ℕ}
    (hi0 : 1 ≤ i) (hi : i ≤ 13) (hj : j ≤ 2)
    (hlim : 2 ^ i * 53 ^ j < 254)
    (hp : (152450047 * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  · exact Nat.not_prime_of_dvd_of_lt (m := 409) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 97) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp

/-- In the complete 8191 core, every simple source of 152450047 is at least 38722311937. -/
theorem supplier_152450047_ge_38722311937_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e) (h3 : 3 ∣ m / 2)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (hq : 152450047 ∈ P) (hp : p ∈ P) (hd : 152450047 ∣ p + 1) :
    38722311937 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 254 := by omega
  obtain ⟨i, j, hi0, hi, hj, hform⟩ := short_cofactor_shape hP hzP E hm4 hm he h3
    h127 h421 h3391 h8191 h13567 hq hp (by decide) hk (hlim.trans_le (by decide : 254 ≤ 254))
  have hEq : p = 152450047 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact no_small_source_152450047 hi0 hi hj (hform ▸ hlim) (hEq ▸ (hP p hp).1)

private def source6945541Weight : ℚ := (6945542 / 6945541) * ratio 1764167413

private def source3472771Weight (longer : Bool) : ℚ :=
  (3472772 / 3472771) * (if longer then source6945541Weight else ratio 111128671)

private def source16381Weight (longer : Bool) : ℚ :=
  (16382 / 16381) * source3472771Weight longer

private def source46019263Weight : ℚ := (46019264 / 46019263) * ratio 11688892801

private def source862207Weight : ℚ := (862208 / 862207) * source1724413Weight

private def source421Weight : ℚ := (422 / 421) * source862207Weight

private def chainWeight (longer : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else
  if p = 5 then 6 / 5 else
  if p = 7 then (8 / 7) * (14 / 13) else
  if p = 13 then 14 / 13 else
  if p = 31 then 1 else
  if p = 127 then (128 / 127) * source430783Weight else
  if p = 211 then (212 / 211) * source421Weight else
  if p = 421 then source421Weight else
  if p = 3391 then (3392 / 3391) * source1736191Weight else
  if p = 8191 then (8192 / 8191) * source16381Weight longer else
  if p = 13567 then (13568 / 13567) * source46019263Weight else
  if p = 16381 then source16381Weight longer else
  if p = 131071 then 1 else
  if p = 430783 then source430783Weight else
  if p = 524287 then (524288 / 524287) * source1048573Weight else
  if p = 862207 then source862207Weight else
  if p = 1048573 then source1048573Weight else
  if p = 1438207 then (1438208 / 1438207) * ratio 304899883 else
  if p = 1724413 then source1724413Weight else
  if p = 1736191 then source1736191Weight else
  if p = 3472771 then source3472771Weight longer else
  if p = 6945541 then source6945541Weight else
  if p = 46019263 then source46019263Weight else
  if p = 92045311 then (92045312 / 92045311) * ratio 11781799807 else
  if p = 152450047 then (152450048 / 152450047) * ratio 38722311937 else
  ratio p

private theorem chainWeight_bounds (longer : Bool) {p : ℕ}
    (hp : 2 ≤ p) (hn31 : p ≠ 31) (hn131071 : p ≠ 131071) :
    1 + 1 / (p : ℚ) ≤ chainWeight longer p ∧ chainWeight longer p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; cases longer <;> decide +kernel
  by_cases h5 : p = 5
  · subst p; cases longer <;> decide +kernel
  by_cases h7 : p = 7
  · subst p; cases longer <;> decide +kernel
  by_cases h13 : p = 13
  · subst p; cases longer <;> decide +kernel
  by_cases h31 : p = 31
  · exact (hn31 h31).elim
  by_cases h127 : p = 127
  · subst p; cases longer <;> decide +kernel
  by_cases h211 : p = 211
  · subst p; cases longer <;> decide +kernel
  by_cases h421 : p = 421
  · subst p; cases longer <;> decide +kernel
  by_cases h3391 : p = 3391
  · subst p; cases longer <;> decide +kernel
  by_cases h8191 : p = 8191
  · subst p; cases longer <;> decide +kernel
  by_cases h13567 : p = 13567
  · subst p; cases longer <;> decide +kernel
  by_cases h16381 : p = 16381
  · subst p; cases longer <;> decide +kernel
  by_cases h131071 : p = 131071
  · exact (hn131071 h131071).elim
  by_cases h430783 : p = 430783
  · subst p; cases longer <;> decide +kernel
  by_cases h524287 : p = 524287
  · subst p; cases longer <;> decide +kernel
  by_cases h862207 : p = 862207
  · subst p; cases longer <;> decide +kernel
  by_cases h1048573 : p = 1048573
  · subst p; cases longer <;> decide +kernel
  by_cases h1438207 : p = 1438207
  · subst p; cases longer <;> decide +kernel
  by_cases h1724413 : p = 1724413
  · subst p; cases longer <;> decide +kernel
  by_cases h1736191 : p = 1736191
  · subst p; cases longer <;> decide +kernel
  by_cases h3472771 : p = 3472771
  · subst p; cases longer <;> decide +kernel
  by_cases h6945541 : p = 6945541
  · subst p; cases longer <;> decide +kernel
  by_cases h46019263 : p = 46019263
  · subst p; cases longer <;> decide +kernel
  by_cases h92045311 : p = 92045311
  · subst p; cases longer <;> decide +kernel
  by_cases h152450047 : p = 152450047
  · subst p; cases longer <;> decide +kernel
  simp only [chainWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071,
    if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207, if_neg h1724413,
    if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h46019263, if_neg h92045311,
    if_neg h152450047]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem chain_mersenne_weights (longer : Bool) :
    ∀ p ∈ mersenneExceptions, 1 ≤ chainWeight longer p := by
  cases longer <;> decide +kernel

private theorem chain_leaf_weights (longer : Bool) :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ chainWeight longer p := by
  cases longer <;> decide +kernel

private theorem chain_products_lt_two (longer : Bool) :
    (1 + 1 / (2 : ℚ) ^ 30) * (((1 + 53 ^ 5 : ℕ) : ℚ) / ((53 ^ 5 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, chainWeight longer p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, chainWeight longer p) * refinedLeafTail)) < 2 := by
  cases longer <;> norm_num [mersenneExceptions, refinedLeafExceptions, leafExceptions,
    Finset.prod_insert, refinedLeafTail, chainWeight, ratio, source6945541Weight, source3472771Weight, source16381Weight,
    source46019263Weight, source862207Weight, source421Weight, source430783Weight,
    source1724413Weight, source1736191Weight, source1048573Weight]

set_option maxHeartbeats 4000000 in
private theorem chain_balance_impossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) (longer : Bool)
    (hn6945541 : longer = false → 6945541 ∉ P)
    (hn13891081 : longer = true → 13891081 ∉ P) : False := by
  classical
  obtain ⟨h430783P, _, h1724413P, h1736191P, h3472771P⟩ :=
    mem_required_sources_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ chainWeight longer p ∧ chainWeight longer p ≤ ratio p :=
    fun p hp => chainWeight_bounds longer (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn131071 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      chainWeight longer c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * chainWeight longer p ≤ chainWeight longer c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      cases longer <;> decide +kernel
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h13 : c = 13
    · subst c
      exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3div).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (hP 7 hc).1 (by decide) (by decide) p hp 13 h13P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (hP 127 hc).1 (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (hP 211 hc).1 (by decide) (by decide) p hp 421 h421P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (hP 421 hc).1 (by decide) (by decide) p hp 862207 h862207P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (hP 3391 hc).1 (by decide) (by decide) p hp 1736191 h1736191P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (hP 8191 hc).1 (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h16381 : c = 16381
    · subst c
      rw [F3 16381 (hP 16381 hc).1 (by decide) (by decide) p hp 3472771 h3472771P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (hP 524287 hc).1 (by decide) (by decide) p hp 1048573 h1048573P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h862207 : c = 862207
    · subst c
      rw [F3 862207 (hP 862207 hc).1 (by decide) (by decide) p hp 1724413 h1724413P hd (by decide)]
      cases longer <;> decide +kernel
    by_cases h13567 : c = 13567
    · subst c
      rcases supplier_13567_cases_with_three_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hp hd with rfl | hfar
      · cases longer <;> decide +kernel
      · exact far_step (c := 13567) (N := 160266970) (by decide) hfar hwp
          (by cases longer <;> decide +kernel)
    by_cases h3472771 : c = 3472771
    · subst c
      have hs := further_simple_source_cases_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp (Or.inl rfl) hd
      have hs' : p = 6945541 ∨ 111128671 ≤ p := by
        rcases hs with hs | hs
        · change p ∈ ({6945541, 111128671} : Finset ℕ) at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr le_rfl
        · exact Or.inr ((by decide : 111128671 ≤ 3472771 * 254 - 1).trans hs)
      cases longer with
      | false =>
        have hfar := hs'.resolve_left (fun heq => hn6945541 rfl (heq ▸ hp))
        exact far_step (c := 3472771) (N := 111128671) (by decide) hfar hwp (by decide +kernel)
      | true =>
        rcases hs' with rfl | hfar
        · decide +kernel
        · exact far_step (c := 3472771) (N := 111128671) (by decide) hfar hwp (by decide +kernel)
    by_cases h6945541 : c = 6945541
    · subst c
      cases longer with
      | false => exact (hn6945541 rfl hc).elim
      | true =>
        have hs := further_simple_source_cases_complete_8191 hP hzP E hm4 hm he3 h3div
          h127P h421P h3391P h8191P h13567P hc hp (Or.inr (Or.inl rfl)) hd
        have hfar := hs.resolve_left (fun hm =>
          hn13891081 rfl ((show p = 13891081 from by simpa [furtherSourceCandidates] using hm) ▸ hp))
        exact far_step (c := 6945541) (N := 1764167413) (by decide) hfar hwp (by decide +kernel)
    by_cases h46019263 : c = 46019263
    · subst c
      have hs := further_simple_source_cases_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp (Or.inr (Or.inr (Or.inr rfl))) hd
      have hfar := hs.resolve_left (by simp [furtherSourceCandidates])
      exact far_step (c := 46019263) (N := 11688892801) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h430783 : c = 430783
    · subst c
      have hfar := supplier_430783_ge_5088839578_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 430783) (N := 5088839578) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h1048573 : c = 1048573
    · subst c
      have hfar := supplier_1048573_ge_2147477503_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1048573) (N := 2147477503) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h1438207 : c = 1438207
    · subst c
      have hfar := supplier_1438207_ge_304899883_with_three_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1438207) (N := 304899883) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h1724413 : c = 1724413
    · subst c
      have hfar := supplier_1724413_ge_1462302223_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1724413) (N := 1462302223) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h1736191 : c = 1736191
    · subst c
      have hfar := supplier_1736191_ge_222232447_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1736191) (N := 222232447) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h92045311 : c = 92045311
    · subst c
      have hfar := supplier_92045311_ge_11781799807_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 92045311) (N := 11781799807) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    by_cases h152450047 : c = 152450047
    · subst c
      have hfar := supplier_152450047_ge_38722311937_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 152450047) (N := 38722311937) (by decide) hfar hwp
        (by cases longer <;> decide +kernel)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    exact (hne (by simp only [chainWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
      if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381,
      if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1048573, if_neg h1438207,
      if_neg h1724413, if_neg h1736191, if_neg h3472771, if_neg h6945541, if_neg h46019263,
      if_neg h92045311, if_neg h152450047])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (chainWeight longer) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ chainWeight longer x ∧ chainWeight longer x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, chainWeight longer p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, chainWeight longer p) * refinedLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), chainWeight longer x ≤ C := by
    apply mersenne_product_sharp (chainWeight longer)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact chain_mersenne_weights longer
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), chainWeight longer x ≤ D := by
    apply refined_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact chain_leaf_weights longer
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (chain_mersenne_weights longer p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (chain_leaf_weights longer p hp))
    (by norm_num [refinedLeafTail])
  have hX : ∏ x ∈ L, chainWeight longer x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm30 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) (chain_products_lt_two longer)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


/-- The complete 8191 core with 524287 and 1048573 requires the next two simple
primes of the 16381 source chain. -/
theorem mem_6945541_and_13891081_of_complete_8191_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) :
    6945541 ∈ P ∧ 13891081 ∈ P := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact chain_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P false
      (fun _ => hn) (fun heq => nomatch heq)
  · by_contra hn
    exact chain_balance_impossible hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P true
      (fun heq => nomatch heq) (fun _ => hn)


/-- The forced simple prime set after completing the three short source links from 16381. -/
def complete8191SourceChainCore : Finset ℕ :=
  {3, 5, 7, 13, 127, 211, 421, 3391, 8191, 13567, 16381, 430783,
    524287, 862207, 1048573, 1438207, 1724413, 1736191, 3472771, 6945541, 13891081}

/-- Every simple prime outside the enlarged complete 8191 core is at least 130634420.
This excludes the two smaller candidates 46019263 and 92045311. -/
theorem additional_prime_ge_130634420_of_complete_8191_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h1048573P : 1048573 ∈ P) :
    (∀ p ∈ P, p ∉ complete8191SourceChainCore → 130634420 ≤ p) ∧ 46019263 ∉ P ∧ 92045311 ∉ P := by
  obtain ⟨h430783P, h1438207P, h1724413P, h1736191P, h3472771P⟩ :=
    mem_required_sources_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  obtain ⟨h6945541P, h13891081P⟩ :=
    mem_6945541_and_13891081_of_complete_8191_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
  have h862207P := mem_862207_of_complete_524287 hP hzP E hm4 hm (by omega) h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P
  have hCore0 := core_subset hP hzP E hm4 hm (by omega) h127P h421P h3391P h8191P
  have hCore : complete8191SourceChainCore ⊆ P := by
    intro p hp
    simp only [complete8191SourceChainCore, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact hCore0 (by decide)
  have hcut : ∀ p ∈ P, p ∉ complete8191SourceChainCore → 130634420 ≤ p := by
    intro p hp hn
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 130634419) hP (by norm_num) E hCore
      (by norm_num [complete8191SourceChainCore, Finset.prod_insert]) p hp hn)
  exact ⟨hcut, fun hp => (by decide : ¬ 130634420 ≤ 46019263) (hcut 46019263 hp (by decide)),
    fun hp => (by decide : ¬ 130634420 ≤ 92045311) (hcut 92045311 hp (by decide))⟩

end OMA.Erdos1052Z53With421.Branch8191
