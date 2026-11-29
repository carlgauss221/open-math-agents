import Erdos1052H2Z53After16777183Complete8191
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

open private ratio leafExceptions from Erdos1052H2Z53Without6781
open private CofactorTable cofactor cofactor_form_after_16777183 from Erdos1052H2Z53After16777183Complete8191

private def source1438207Certificates : List (ℕ × ℕ) := [(2, 709), (4, 3), (8, 5), (16, 3), (32, 29), (64, 3), (106, 3), (128, 5)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem checked_source_1438207 :
    CofactorTable 1438207 212 0 ∅ source1438207Certificates := by
  unfold CofactorTable
  intro j a b c d
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide +kernel

private theorem no_internal_source_of_1438207 :
    ∀ p ∈ coreWith16777183Complete8191, ¬ 1438207 ∣ p + 1 := by
  decide +kernel

/-- The candidate 53-leaf 1438207 can only have simple sources of size at least 304899883. -/
theorem supplier_1438207_ge_304899883_complete_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (h3 : 3 ∣ m / 2)
    (hC : coreWith16777183Complete8191 ⊆ P)
    (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : 304899883 ≤ p := by
  by_contra! hnear
  have hpC : p ∉ coreWith16777183Complete8191 := fun h => no_internal_source_of_1438207 p h hd
  obtain ⟨k, hk⟩ := hd
  have hklim : k < 212 := by omega
  have hcore (r : ℕ) (hr : r ∈ P) (hrk : 2 * r ≤ k) :
      r ∈ coreWith16777183Complete8191 := by
    by_contra hn
    have h := additional_prime_ge_1438207_after_16777183_complete_8191 hP E hm4 h3 hC r hr hn
    omega
  obtain ⟨i, j, a, b, c, d, hi0, hi, hj, ha, hb, hc, hd, heq⟩ :=
    cofactor_form_after_16777183 hP E hm4 h3 hC hp hpC (by decide) hk
      (hklim.trans (by decide)) hcore
  have hEq : p = 1438207 * cofactor i j a b c d - 1 := by rw [← heq, ← hk, Nat.add_sub_cancel]
  rcases checked_source_1438207 ⟨j,hj⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ⟨i,hi⟩ hi0
    (heq ▸ hklim) (Nat.zero_le _) with h | h
  · exact (Finset.notMem_empty _ h).elim
  · exact Nat.not_prime_of_dvd_of_lt h.2.2 h.1 h.2.1 (hEq ▸ (hP p hp).1)

private def expandedWeight (p : ℕ) : ℚ :=
  if p = 3 then (8 / 5) else
  if p = 5 then (6 / 5) else
  if p = 7 then ((8 / 7) * (14 / 13)) else
  if p = 13 then (14 / 13) else
  if p = 31 then 1 else
  if p = 127 then ((128 / 127) * ((430784 / 430783) * ratio 38722222303)) else
  if p = 211 then ((212 / 211) * ((422 / 421) * ((862208 / 862207) * ((1724414 / 1724413) * ratio 1462302223)))) else
  if p = 421 then ((422 / 421) * ((862208 / 862207) * ((1724414 / 1724413) * ratio 1462302223))) else
  if p = 3391 then ((3392 / 3391) * ratio 1736191) else
  if p = 8191 then ((8192 / 8191) * ((16382 / 16381) * ratio 3472771)) else
  if p = 13567 then ((13568 / 13567) * ratio 46019263) else
  if p = 16381 then ((16382 / 16381) * ratio 3472771) else
  if p = 131071 then 1 else
  if p = 430783 then ((430784 / 430783) * ratio 38722222303) else
  if p = 524287 then ((524288 / 524287) * ratio 16777183) else
  if p = 862207 then ((862208 / 862207) * ((1724414 / 1724413) * ratio 1462302223)) else
  if p = 1438207 then ((1438208 / 1438207) * ratio 304899883) else
  if p = 1724413 then ((1724414 / 1724413) * ratio 1462302223) else ratio p

set_option maxHeartbeats 1500000 in
private theorem expandedWeight_bounds {p : ℕ}
    (hp : 2 ≤ p) (hn31 : p ≠ 31) (hn131071 : p ≠ 131071) :
    1 + 1 / (p : ℚ) ≤ expandedWeight p ∧ expandedWeight p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h5 : p = 5
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h7 : p = 7
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h13 : p = 13
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h31 : p = 31
  · exact (hn31 h31).elim
  by_cases h127 : p = 127
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h211 : p = 211
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h421 : p = 421
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h3391 : p = 3391
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h8191 : p = 8191
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h13567 : p = 13567
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h16381 : p = 16381
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h131071 : p = 131071
  · exact (hn131071 h131071).elim
  by_cases h430783 : p = 430783
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h524287 : p = 524287
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h862207 : p = 862207
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h1438207 : p = 1438207
  · subst p; norm_num [expandedWeight, ratio]
  by_cases h1724413 : p = 1724413
  · subst p; norm_num [expandedWeight, ratio]
  simp only [expandedWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1438207, if_neg h1724413]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem expanded_mersenne_weights : ∀ p ∈ mersenneExceptions, 1 ≤ expandedWeight p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [expandedWeight, ratio]

private theorem expanded_leaf_weights : ∀ p ∈ refinedLeafExceptions, 1 ≤ expandedWeight p := by
  intro p hp
  simp only [refinedLeafExceptions, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [expandedWeight, ratio]

private theorem expanded_products_lt_two :
    (1 + 1 / (2 : ℚ) ^ 30) * (((1 + 53 ^ 5 : ℕ) : ℚ) / ((53 ^ 5 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, expandedWeight p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, expandedWeight p) * refinedLeafTail)) < 2 := by
  norm_num [mersenneExceptions, refinedLeafExceptions, leafExceptions, Finset.prod_insert,
    expandedWeight, ratio, refinedLeafTail]

set_option maxHeartbeats 4000000 in
/-- If 3 divides the half valuation, the complete 8191 and 524287 core requires 1048573. -/
theorem mem_1048573_of_complete_8191_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P) :
    1048573 ∈ P := by
  classical
  by_contra hAbsent
  have hC := coreWith16777183Complete8191_subset hP hzP E hm4 hm he h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P hAbsent
  have h430783P := hC (by decide : 430783 ∈ coreWith16777183Complete8191)
  have h862207P := hC (by decide : 862207 ∈ coreWith16777183Complete8191)
  have h1724413P := hC (by decide : 1724413 ∈ coreWith16777183Complete8191)
  have h16777183P := hC (by decide : 16777183 ∈ coreWith16777183Complete8191)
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ expandedWeight p ∧ expandedWeight p ≤ ratio p :=
    fun p hp => expandedWeight_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn131071 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      expandedWeight c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * expandedWeight p ≤ expandedWeight c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [expandedWeight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [expandedWeight]
    by_cases h13 : c = 13
    · subst c
      exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3div).elim
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [expandedWeight, ratio]
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [expandedWeight, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 862207 h862207P hd (by decide)]
      norm_num [expandedWeight, ratio]
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [expandedWeight, ratio]
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (by norm_num) (by decide) (by decide) p hp 16777183 h16777183P hd (by decide)]
      norm_num [expandedWeight, ratio]
    by_cases h862207 : c = 862207
    · subst c
      rw [F3 862207 (by norm_num) (by decide) (by decide) p hp 1724413 h1724413P hd (by decide)]
      norm_num [expandedWeight, ratio]
    by_cases h3391 : c = 3391
    · subst c
      have hfar : 1736191 ≤ p := by
        rcases supplier_3391_cases_with_13567_16381_and_three hP hzP E hm4 hm he3 h3div
          h127P h421P h3391P h8191P h13567P h16381P hp hd with hp' | hp' | hb <;> omega
      exact far_step (c := 3391) (N := 1736191) (by decide) hfar hwp
        (by norm_num [expandedWeight, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_ge_46019263_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hp hd
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [expandedWeight, ratio])
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
        (by norm_num [expandedWeight, ratio])
    by_cases h430783 : c = 430783
    · subst c
      have hfar := supplier_430783_ge_38722222303_complete_8191 hP E hm4 h3div hC hp hd
      exact far_step (c := 430783) (N := 38722222303) (by decide) hfar hwp
        (by norm_num [expandedWeight, ratio])
    by_cases h1438207 : c = 1438207
    · subst c
      have hfar := supplier_1438207_ge_304899883_complete_8191 hP E hm4 h3div hC hp hd
      exact far_step (c := 1438207) (N := 304899883) (by decide) hfar hwp
        (by norm_num [expandedWeight, ratio])
    by_cases h1724413 : c = 1724413
    · subst c
      have hfar := supplier_1724413_ge_1462302223_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1724413) (N := 1462302223) (by decide) hfar hwp
        (by norm_num [expandedWeight, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    exact (hne (by simp only [expandedWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191, if_neg h13567, if_neg h16381, if_neg h131071, if_neg h430783, if_neg h524287, if_neg h862207, if_neg h1438207, if_neg h1724413])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (expandedWeight) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ expandedWeight x ∧ expandedWeight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, expandedWeight p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, expandedWeight p) * refinedLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), expandedWeight x ≤ C := by
    apply mersenne_product_sharp (expandedWeight)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact expanded_mersenne_weights
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), expandedWeight x ≤ D := by
    apply refined_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact expanded_leaf_weights
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (expanded_mersenne_weights p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (expanded_leaf_weights p hp))
    (by norm_num [refinedLeafTail])
  have hX : ∏ x ∈ L, expandedWeight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm30 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) expanded_products_lt_two
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

end OMA.Erdos1052Z53With421.Branch8191
