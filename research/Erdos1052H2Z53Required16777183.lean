import Erdos1052H2Z53RefinedLeafCap
import Erdos1052H2Z53SaturatedSupplierBounds
import Erdos1052H2Z53MersenneSuppliersWith16381
import Erdos1052H2Z53Source16381With524287
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private ratio weight weightThree leafExceptions mem_prime_filter_of_dvd
  dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781
open private weightBySource b176383 b107773 b13BySource b7BySource b53887BySource
  b421BySource b211BySource coreWith107773And131071_subset
  from Erdos1052H2Z53Required107773With16381
open private weightNo524287 weightNo524287_bounds b27127Cut b3391Cut b430783Cut b127Cut
  b4194271Cut b131071Cut from Erdos1052H2Z53No524287Closure

private def b16777183 : ℚ := (16777184 / 16777183) * ratio 14227051183

private def b524287BySource (has16777183 : Bool) : ℚ :=
  (524288 / 524287) * (if has16777183 then b16777183 else ratio 1778381503)
private def b16381Far : ℚ := (16382 / 16381) * ratio 33548287
private def b8191Far : ℚ := (8192 / 8191) * b16381Far

private def weightSaturated (has16777183 : Bool) (p : ℕ) : ℚ :=
  if p = 524287 then b524287BySource has16777183
  else if p = 16777183 then (if has16777183 then b16777183 else ratio p)
  else if p = 92045311 then (if has16777183 then 1 else ratio p)
  else if p = 152450047 then (if has16777183 then 1 else ratio p)
  else if p = 1438207 then 1 else
  if p = 16381 then b16381Far else if p = 8191 then b8191Far else weightNo524287 false p

private theorem weightSaturated_bounds (has16777183 : Bool) {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h13567 : p ≠ 13567) (h1438207 : p ≠ 1438207)
    (h92045311 : has16777183 = true → p ≠ 92045311)
    (h152450047 : has16777183 = true → p ≠ 152450047) :
    1 + 1 / (p : ℚ) ≤ weightSaturated has16777183 p ∧ weightSaturated has16777183 p ≤ ratio p := by
  by_cases h524287 : p = 524287
  · subst p; cases has16777183 <;> norm_num [weightSaturated, b524287BySource, b16777183, ratio]
  by_cases h16777183 : p = 16777183
  · subst p; cases has16777183 <;> norm_num [weightSaturated, b16777183, ratio]
  by_cases hp92045311 : p = 92045311
  · subst p
    by_cases hb : has16777183 = true
    · exact (h92045311 hb rfl).elim
    · norm_num [weightSaturated, ratio, Bool.eq_false_iff.mpr hb]
  by_cases hp152450047 : p = 152450047
  · subst p
    by_cases hb : has16777183 = true
    · exact (h152450047 hb rfl).elim
    · norm_num [weightSaturated, ratio, Bool.eq_false_iff.mpr hb]
  by_cases h16381 : p = 16381
  · subst p; norm_num [weightSaturated, b16381Far, ratio]
  by_cases h8191 : p = 8191
  · subst p; norm_num [weightSaturated, b8191Far, b16381Far, ratio]
  simpa only [weightSaturated, if_neg h524287, if_neg h16777183, if_neg hp92045311, if_neg hp152450047, if_neg h1438207, if_neg h16381, if_neg h8191]
    using weightNo524287_bounds false hp h31 h13567 h524287

private theorem mersenne_weights_saturated (has16777183 : Bool) :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightSaturated has16777183 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases has16777183 <;>
    norm_num [weightSaturated, weightNo524287, weightBySource, weightThree, weight, ratio,
      b7BySource, b13BySource, b176383, b127Cut, b430783Cut, b8191Far, b16381Far,
      b131071Cut, b524287BySource, b16777183]

private theorem leaf_weights_saturated (has16777183 : Bool) :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ weightSaturated has16777183 p := by
  intro p hp
  simp only [refinedLeafExceptions, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases has16777183 <;>
    norm_num [weightSaturated, weightNo524287, weightBySource, weightThree, weight, ratio,
      b211BySource, b421BySource, b53887BySource, b107773, b3391Cut, b27127Cut]

private theorem saturated_products_lt_two (has16777183 : Bool) :
    (1 + 1 / (2 : ℚ) ^ 34) * (((1 + 53 ^ 5 : ℕ) : ℚ) / ((53 ^ 5 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weightSaturated has16777183 p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, weightSaturated has16777183 p) * refinedLeafTail)) < 2 := by
  cases has16777183 <;> norm_num [mersenneExceptions, refinedLeafExceptions, leafExceptions, Finset.prod_insert,
    weightSaturated, weightNo524287, weightBySource, weightThree, weight, ratio,
    b7BySource, b13BySource, b176383, b127Cut, b430783Cut, b8191Far, b16381Far, b131071Cut,
    b524287BySource, b16777183, b211BySource, b421BySource, b53887BySource, b107773, b3391Cut, b27127Cut,
    refinedLeafTail]

set_option maxHeartbeats 3500000 in
private theorem impossible_saturated_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P)
    (has16777183 : Bool) (h16777183P : has16777183 = true ↔ 16777183 ∈ P)
    (hn92045311 : has16777183 = true → 92045311 ∉ P)
    (hn152450047 : has16777183 = true → 152450047 ∉ P)
    (h16777183Cut : has16777183 = true → ∀ p ∈ P, 16777183 ∣ p + 1 → 14227051183 ≤ p) :
    False := by
  classical
  have he4 : 4 ≤ e := (by decide : 4 ≤ 5).trans he
  have he3 : 3 ≤ e := (by decide : 3 ≤ 5).trans he
  have h524287P := mem_524287_of_large_16381_branch hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783
  have hn1438207 : 1438207 ∉ P := fun h =>
    not_both_524287_and_1438207_with_16381 hP hzP E hm4 hm he4 h127P h421P
      h3391P h8191P h16381P hn13567 hn43783 h176383 h430783 ⟨h524287P, h⟩
  obtain ⟨hm34, h27127Cut, h430783Cut, h524287Cut⟩ :=
    supplier_bounds_with_16381_and_524287 hP hzP E hm4 hm he h127P h421P h3391P h8191P
      h16381P hn13567 hn43783 h176383 h430783
  have h131071Cut := (mersenne_supplier_cutoffs_with_16381_176383_430783_524287
    hP hzP E hm4 hm he4 h127P h421P h3391P h8191P h16381P hn13567 hn43783
    h176383 h430783 h524287P).1
  have h27127P := mem_27127_of_mem_16381 hP hzP E hm4 hm he4 h127P h421P h3391P
    h8191P h16381P hn13567
  have h53887P := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E hm4 hm he4
    h127P h421P h3391P h8191P h16381P hn13567 hn43783
  have h107773P := (mem_107773_and_131071_with_16381 hP hzP E hm4 hm he4 h127P h421P
    h3391P h8191P h16381P hn13567 hn43783).1
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightSaturated has16777183 p ∧ weightSaturated has16777183 p ≤ ratio p :=
    fun p hp => weightSaturated_bounds has16777183 (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp)) (fun h => hn1438207 (h ▸ hp))
      (fun hb h => hn92045311 hb (h ▸ hp)) (fun hb h => hn152450047 hb (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightSaturated has16777183 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightSaturated has16777183 p ≤ weightSaturated has16777183 c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightSaturated, weightNo524287, weightBySource, weightThree, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightSaturated, weightNo524287, weightBySource, b7BySource]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 176383 h176383 hd (by decide)]
      norm_num [weightSaturated, weightNo524287, weightBySource, b13BySource]
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783 hd (by decide)]
      norm_num [weightSaturated, weightNo524287, b127Cut]
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightSaturated, weightNo524287, weightBySource, b211BySource]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [weightSaturated, weightNo524287, weightBySource, b421BySource]
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 27127 h27127P hd (by decide)]
      norm_num [weightSaturated, weightNo524287, b3391Cut]
    by_cases h27127 : c = 27127
    · subst c
      exact far_step (c := 27127) (N := 888734773) (by decide) (h27127Cut p hp hd) hwp
        (by norm_num [weightSaturated, weightNo524287, b27127Cut, ratio])
    by_cases h53887 : c = 53887
    · subst c
      rw [F3 53887 (by norm_num) (by decide) (by decide) p hp 107773 h107773P hd (by decide)]
      norm_num [weightSaturated, weightNo524287, weightBySource, b53887BySource]
    by_cases h107773 : c = 107773
    · subst c
      have hfar := (supplier_107773_cutoff_with_8191 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P h53887P hp hd).resolve_left (fun h => by
          have h13 : 13 ∣ p + 1 := by rw [h]; decide
          have heq := F3 13 (by norm_num) (by decide) (by decide)
            p hp 176383 h176383 h13 (by decide)
          clear * - heq h
          omega)
      exact far_step (c := 107773) (N := 605468713) (by decide) hfar hwp
        (by norm_num [weightSaturated, weightNo524287, weightBySource, b107773, ratio])
    by_cases h176 : c = 176383
    · subst c
      have hfar := supplier_176383_ge_179205127_with_8191 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P h53887P h176383 hp hd
      exact far_step (c := 176383) (N := 179205127) (by decide) hfar hwp
        (by norm_num [weightSaturated, weightNo524287, weightBySource, b176383, ratio])
    by_cases h430 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 882243583) (by decide) (h430783Cut p hp hd) hwp
        (by norm_num [weightSaturated, weightNo524287, b430783Cut, ratio])
    by_cases h143 : c = 1438207
    · subst c
      exact (hn1438207 hc).elim
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [weightSaturated, b8191Far]
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_33548287_with_176383_430783 hP hzP E hm4 hm he
        h127P h421P h3391P h8191P h16381P hn13567 hn43783 h176383 h430783 hp hd
      exact far_step (c := 16381) (N := 33548287) (by decide) hfar hwp
        (by norm_num [weightSaturated, b16381Far, ratio])
    by_cases h131071 : c = 131071
    · subst c
      exact far_step (c := 131071) (N := 67108351) (by decide) (h131071Cut p hp hd) hwp
        (by norm_num [weightSaturated, weightNo524287, b131071Cut, ratio])
    by_cases h524287 : c = 524287
    · subst c
      by_cases hb : has16777183 = true
      · rw [F3 524287 (hP _ h524287P).1 (by decide) (by decide)
          p hp 16777183 (h16777183P.mp hb) hd (by decide)]
        norm_num [weightSaturated, b524287BySource, hb]
      · have hfar := (h524287Cut p hp hd).resolve_left (fun h => hb (h16777183P.mpr (h ▸ hp)))
        exact far_step (c := 524287) (N := 1778381503) (by decide) hfar hwp
          (by norm_num [weightSaturated, b524287BySource, ratio, Bool.eq_false_iff.mpr hb])
    by_cases h16777183 : c = 16777183
    · subst c
      have hb := h16777183P.mpr hc
      exact far_step (c := 16777183) (N := 14227051183) (by decide)
        (h16777183Cut hb p hp hd) hwp (by norm_num [weightSaturated, b16777183, ratio, hb])
    by_cases h92045311 : c = 92045311
    · subst c
      by_cases hb : has16777183 = true
      · exact (hn92045311 hb hc).elim
      · exact (hne (by simp [weightSaturated, Bool.eq_false_iff.mpr hb])).elim
    by_cases h152450047 : c = 152450047
    · subst c
      by_cases hb : has16777183 = true
      · exact (hn152450047 hb hc).elim
      · exact (hne (by simp [weightSaturated, Bool.eq_false_iff.mpr hb])).elim
    by_cases h4194 : c = 4194271
    · subst c
      have hfar := supplier_4194271_arithmetic_lower (hP p hp).1 (hP p hp).2 hd
      exact far_step (c := 4194271) (N := 33554167) (by decide) hfar hwp
        (by norm_num [weightSaturated, weightNo524287, b4194271Cut, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weightSaturated, weightNo524287, weightBySource, weightThree, weight, h3, h5, h7,
      h13, h127, h211, h421, h3391, h27127, h53887, h107773, h176, h430, h143,
      h8191, h16381, h131071, h4194, h31, h13567, h524287, h16777183, h92045311, h152450047])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weightSaturated has16777183) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightSaturated has16777183 x ∧ weightSaturated has16777183 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightSaturated has16777183 p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, weightSaturated has16777183 p) * refinedLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightSaturated has16777183 x ≤ C := by
    apply mersenne_product_sharp (weightSaturated has16777183)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_weights_saturated has16777183
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightSaturated has16777183 x ≤ D := by
    apply refined_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_weights_saturated has16777183
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (mersenne_weights_saturated has16777183 p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (leaf_weights_saturated has16777183 p hp))
    (by norm_num [refinedLeafTail])
  have hX : ∏ x ∈ L, weightSaturated has16777183 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm34 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) (saturated_products_lt_two has16777183)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- In the saturated 16381 branch, 16777183 is forced as a source of 524287. -/
theorem mem_16777183_with_16381_176383_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) : 16777183 ∈ P := by
  by_contra hn16777183
  exact impossible_saturated_balance hP hzP E hm4 hm he h127P h421P h3391P h8191P
    h16381P hn13567 hn43783 h176383 h430783 false (by simp [hn16777183])
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- The lower bound for suppliers of 16777183 forces one of two further 53-leaves. -/
theorem mem_92045311_or_152450047_of_16777183_supplier_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P)
    (h16777183Cut : ∀ p ∈ P, 16777183 ∣ p + 1 → 14227051183 ≤ p) :
    92045311 ∈ P ∨ 152450047 ∈ P := by
  have h16777183 := mem_16777183_with_16381_176383_430783 hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783 h176383 h430783
  by_contra! hn
  exact impossible_saturated_balance hP hzP E hm4 hm he h127P h421P h3391P h8191P
    h16381P hn13567 hn43783 h176383 h430783 true (by simp [h16777183])
    (fun _ => hn.1) (fun _ => hn.2) (fun _ => h16777183Cut)

/-- The forced prime is the unique simple source of 524287. -/
theorem simple_supplier_of_524287_in_saturated_16381_branch {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) :
    16777183 ∈ P ∧ ∀ p ∈ P, 524287 ∣ p + 1 → p = 16777183 := by
  have h16777183 := mem_16777183_with_16381_176383_430783 hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783 h176383 h430783
  refine ⟨h16777183, ?_⟩
  have h524287 := mem_524287_of_large_16381_branch hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  intro p hp hd
  exact F3 524287 (hP 524287 h524287).1 (by decide) (by decide)
    p hp 16777183 h16777183 hd (by decide)

/-- The enlarged core includes the forced source of 524287. -/
def coreWith16777183 : Finset ℕ :=
  insert 16777183 (insert 524287 (insert 430783 (insert 176383 coreWith107773And131071)))

/-- The forced source of 524287 increases the cutoff for additional simple primes. -/
theorem additional_prime_ge_8035389_with_16777183 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) :
    ∀ p ∈ P, p ∉ coreWith16777183 → 8035389 ≤ p := by
  have hC := coreWith107773And131071_subset hP hzP E hm4 hm ((by decide : 4 ≤ 5).trans he)
    h127P h421P h3391P h8191P h16381P hn13567 hn43783
  have h524287 := mem_524287_of_large_16381_branch hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783
  have h16777183 := mem_16777183_with_16381_176383_430783 hP hzP E hm4 hm he
    h127P h421P h3391P h8191P h16381P hn13567 hn43783 h176383 h430783
  have hD : coreWith16777183 ⊆ P := Finset.insert_subset h16777183
    (Finset.insert_subset h524287 (Finset.insert_subset h430783 (Finset.insert_subset h176383 hC)))
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 8035388) hP (by norm_num) E hD
    (by norm_num [coreWith16777183, coreWith107773And131071, core8191, Finset.prod_insert]) p hp hn)

/-- The original integer in the saturated incomplete 16381 cores is divisible by 16777183. -/
theorem large_h2_3391_incomplete_cores_with_16381_176383_430783_requires_16777183 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd16381 : 16381 ∣ n)
    (hd176383 : 176383 ∣ n) (hd430783 : 430783 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    16777183 ∣ n := by
  obtain ⟨hd8191, hn13567, _⟩ :=
    large_h2_3391_incomplete_cores_require_27127 h hS he h4 ha hd3391 hBase hAbsent
  have hn43783 : ¬ 43783 ∣ n := fun hd43783 =>
    large_h2_3391_incomplete_cores_not_both_16381_43783 h hS he h4 ha hd3391 hBase hAbsent
      ⟨hd16381, hd43783⟩
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hn => (Finset.mem_filter.mp hn).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide) (hBase 127 (by decide))
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide) (hBase 421 (by decide))
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have h176383 := mem_of_dvd 176383 (by norm_num) (by decide) (by decide) hd176383
  have h430783 := mem_of_dvd 430783 (by norm_num) (by decide) (by decide) hd430783
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  exact dvd_of_mem_prime_filter (mem_16777183_with_16381_176383_430783 hP hzP E h4
    (Nat.succ_le_of_lt ha) ((by decide : 5 ≤ 32).trans he32)
    h127 h421 h3391 h8191 h16381 (fun hp => hn13567 (dvd_of_mem_prime_filter hp))
    (fun hp => hn43783 (dvd_of_mem_prime_filter hp)) h176383 h430783)

end OMA.Erdos1052Z53With421.Branch8191
