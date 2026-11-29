import Erdos1052H2Z53Source13With16381And27127
import Erdos1052H2Z53Source421With8191
import Erdos1052H2Z53Incomplete3391Cores
import Erdos1052H2Z53Source53887
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supplier_53887_cutoff_of_mem_6781)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private ratio weight weightThree weightThree_bounds b127 b16381 b8191Three b3391Near
  b27127 b131071 leafExceptions leafTail leaf_cap_for_weight
  core_subset mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

/- The source bounds depend on whether 53887 is absent or is present with
   176383 and 107773 absent. -/
private def b13BySource (has53887 : Bool) : ℚ :=
  (14 / 13) * ratio (if has53887 then 570829 else 176383)

private def b7BySource (has53887 : Bool) : ℚ := (8 / 7) * b13BySource has53887

private def b53887Far : ℚ := (53888 / 53887) * ratio 3448767

private def b421BySource (has53887 : Bool) : ℚ :=
  (422 / 421) * (if has53887 then b53887Far else ratio 862207)

private def b211BySource (has53887 : Bool) : ℚ := (212 / 211) * b421BySource has53887
private def b524287Even : ℚ := (524288 / 524287) * ratio 1048573

private def weightBySource (has53887 : Bool) (p : ℕ) : ℚ :=
  if p = 7 then b7BySource has53887 else if p = 13 then b13BySource has53887 else
  if p = 211 then b211BySource has53887 else if p = 421 then b421BySource has53887 else
  if p = 3391 then b3391Near else if p = 27127 then b27127 else
  if p = 53887 then (if has53887 then b53887Far else ratio p) else
  if p = 131071 then b131071 else
  if p = 524287 then b524287Even else weightThree p

private theorem weightBySource_bounds (has53887 : Bool) {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h13567 : p ≠ 13567) :
    1 + 1 / (p : ℚ) ≤ weightBySource has53887 p ∧ weightBySource has53887 p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; cases has53887 <;> norm_num [weightBySource, b7BySource, b13BySource, ratio]
  by_cases h13 : p = 13
  · subst p; cases has53887 <;> norm_num [weightBySource, b13BySource, ratio]
  by_cases h211 : p = 211
  · subst p; cases has53887 <;> norm_num [weightBySource, b211BySource, b421BySource, b53887Far, ratio]
  by_cases h421 : p = 421
  · subst p; cases has53887 <;> norm_num [weightBySource, b421BySource, b53887Far, ratio]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightBySource, b3391Near, b27127, ratio]
  by_cases h27127 : p = 27127
  · subst p; norm_num [weightBySource, b27127, ratio]
  by_cases h53887 : p = 53887
  · subst p; cases has53887 <;> norm_num [weightBySource, b53887Far, ratio]
  by_cases h131071 : p = 131071
  · subst p; norm_num [weightBySource, b131071, ratio]
  by_cases h524287 : p = 524287
  · subst p; norm_num [weightBySource, b524287Even, ratio]
  simpa only [weightBySource, if_neg h7, if_neg h13, if_neg h211, if_neg h421, if_neg h3391,
    if_neg h27127, if_neg h53887, if_neg h131071, if_neg h524287]
    using weightThree_bounds hp h31 h13567

private theorem mersenne_weights_by_source (has53887 : Bool) :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightBySource has53887 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases has53887 <;>
    norm_num [weightBySource, weightThree, weight, ratio,
      b7BySource, b13BySource, b127, b8191Three, b16381, b131071, b524287Even]

private theorem leaf_weights_by_source (has53887 : Bool) :
    ∀ p ∈ leafExceptions, 1 ≤ weightBySource has53887 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> cases has53887 <;>
    norm_num [weightBySource, weightThree, weight, ratio,
      b211BySource, b421BySource, b53887Far, b3391Near, b27127]

private theorem products_by_source_lt_two (has53887 : Bool) :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weightBySource has53887 p) * (536870912 / 536870911)) *
      ((∏ p ∈ leafExceptions, weightBySource has53887 p) * leafTail)) < 2 := by
  cases has53887 <;> norm_num [mersenneExceptions, leafExceptions, Finset.prod_insert,
    weightBySource, weightThree, weight, ratio, b7BySource, b13BySource, b127, b8191Three,
    b16381, b131071, b524287Even, b211BySource, b421BySource, b53887Far, b3391Near, b27127, leafTail]

set_option maxHeartbeats 3500000 in
private theorem impossible_balance_with_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (has53887 : Bool) (h53887P : has53887 = true ↔ 53887 ∈ P)
    (hn176383 : has53887 = true → 176383 ∉ P)
    (hn107773 : has53887 = true → 107773 ∉ P) : False := by
  classical
  have h27127P := mem_27127_of_mem_16381 hP hzP E hm4 hm he h127P h421P h3391P h8191P
    h16381P hn13567
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightBySource has53887 p ∧ weightBySource has53887 p ≤ ratio p :=
    fun p hp => weightBySource_bounds has53887 (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightBySource has53887 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightBySource has53887 p ≤ weightBySource has53887 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightBySource, weightThree, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightBySource, b7BySource]
    by_cases h13 : c = 13
    · subst c
      have hs := supplier_13_eq_or_ge_570829_of_mem_16381_27127 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P h16381P h27127P hn43783 hp hd
      by_cases hb : has53887 = true
      · have hfar := hs.resolve_left (fun heq => hn176383 hb (heq ▸ hp))
        exact far_step (c := 13) (N := 570829) (by decide) hfar hwp
          (by norm_num [weightBySource, b13BySource, ratio, hb])
      · have hf : has53887 = false := Bool.eq_false_iff.mpr hb
        have hfar : 176383 ≤ p := by
          rcases hs with rfl | hfar
          · exact le_rfl
          · exact (by decide : 176383 ≤ 570829).trans hfar
        exact far_step (c := 13) (N := 176383) (by decide) hfar hwp
          (by norm_num [weightBySource, b13BySource, ratio, hf])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [weightBySource, weightThree, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightBySource, b211BySource]
    by_cases h421 : c = 421
    · subst c
      by_cases hb : has53887 = true
      · have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 (h53887P.mp hb) hd (by decide)
        rw [heq]
        norm_num [weightBySource, b421BySource, b53887Far, hb]
      · have hf : has53887 = false := Bool.eq_false_iff.mpr hb
        have hfar := supplier_421_kept_ge_862207_of_mem_8191 hP hzP E hm4 hm he3
          h127P h421P h3391P h8191P (fun h => hb (h53887P.mpr h)) hp hd hmin
        exact far_step (c := 421) (N := 862207) (by decide) hfar hwp
          (by norm_num [weightBySource, b421BySource, ratio, hf])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 27127 h27127P hd (by decide)]
      norm_num [weightBySource, b3391Near]
    by_cases h27127 : c = 27127
    · subst c
      have hfar := supplier_27127_ge_22840933 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 27127) (N := 22840933) (by decide) hfar hwp
        (by norm_num [weightBySource, b27127, ratio])
    by_cases h53887 : c = 53887
    · subst c
      have hb := h53887P.mpr hc
      have hfar := (supplier_53887_cutoff_of_mem_6781 hP hzP E hm4 hm he hp hd).resolve_left
        (fun heq => hn107773 hb (heq ▸ hp))
      exact far_step (c := 53887) (N := 3448767) (by decide) hfar hwp
        (by norm_num [weightBySource, b53887Far, ratio, hb])
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [weightBySource, weightThree, b8191Three, b16381]
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
        (by norm_num [weightBySource, weightThree, b16381, ratio])
    by_cases h131071 : c = 131071
    · subst c
      have hfar := supplier_131071_ge_4194271 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightBySource, b131071, ratio])
    by_cases h524287 : c = 524287
    · subst c
      have hpodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
      have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
      obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := by clear * - hk; omega
      have hkeven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
      have hk2 := Nat.le_of_dvd hkpos hkeven
      have hfar : 1048573 ≤ p := by clear * - hk hk2; omega
      exact far_step (c := 524287) (N := 1048573) (by decide) hfar hwp
        (by norm_num [weightBySource, b524287Even, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weightBySource, weightThree, weight, h7, h13, h211, h421, h3391,
      h27127, h53887, h131071, h524287, h3, h5, h127, h8191, h16381, h31, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weightBySource has53887) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightBySource has53887 x ∧ weightBySource has53887 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightBySource has53887 p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightBySource has53887 p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightBySource has53887 x ≤ C := by
    apply mersenne_product_sharp (weightBySource has53887)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_weights_by_source has53887
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightBySource has53887 x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_weights_by_source has53887
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (mersenne_weights_by_source has53887 p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (leaf_weights_by_source has53887 p hp))
    (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightBySource has53887 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) (products_by_source_lt_two has53887)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- In the large 8191 and 16381 branch, the absence of 13567 and 43783 forces 53887. -/
theorem mem_53887_of_mem_8191_16381_without_13567_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    53887 ∈ P := by
  by_contra hn53887
  exact impossible_balance_with_supplier_bounds hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 false (by simp [hn53887])
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- The large 16381 branch requires a low simple supplier of 13 or 53887. -/
theorem mem_176383_or_107773_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    176383 ∈ P ∨ 107773 ∈ P := by
  by_contra! hn
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783
  exact impossible_balance_with_supplier_bounds hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 true (by simp [h53887])
    (fun _ => hn.1) (fun _ => hn.2)

/-- The large 16381 branch of the original integer requires 53887 and a small supplier. -/
theorem large_h2_8191_16381_requires_53887_and_supplier {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hd16381 : 16381 ∣ n) (hn13567 : ¬ 13567 ∣ n) (hn43783 : ¬ 43783 ∣ n) :
    53887 ∣ n ∧ (176383 ∣ n ∨ 107773 ∣ n) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hpd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  have h13567P : 13567 ∉ P := fun hp => hn13567 (dvd_of_mem_prime_filter hp)
  have h43783P : 43783 ∉ P := fun hp => hn43783 (dvd_of_mem_prime_filter hp)
  have hm : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have he4 : 4 ≤ n.factorization 53 := (by decide : 4 ≤ 32).trans he32
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783
    hP hzP E h4 hm he4 h127 h421 h3391 h8191 h16381 h13567P h43783P
  have hsupplier := mem_176383_or_107773_with_16381
    hP hzP E h4 hm he4 h127 h421 h3391 h8191 h16381 h13567P h43783P
  exact ⟨dvd_of_mem_prime_filter h53887,
    hsupplier.imp dvd_of_mem_prime_filter dvd_of_mem_prime_filter⟩

/-- Divisibility by 53887 in the large 8191 and 16381 branch of the original integer. -/
theorem large_h2_8191_16381_without_13567_43783_requires_53887 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hd16381 : 16381 ∣ n) (hn13567 : ¬ 13567 ∣ n) (hn43783 : ¬ 43783 ∣ n) :
    53887 ∣ n :=
  (large_h2_8191_16381_requires_53887_and_supplier h hS he h4 ha hd3391 hd8191
    hd16381 hn13567 hn43783).1

/-- Every further simple prime in the enlarged 16381 and 53887 core is at least 37050. -/
theorem additional_prime_ge_37050_with_16381_53887 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    ∀ p ∈ P, p ∉ insert 53887 (insert 16381 (insert 27127 core8191)) → 37050 ≤ p := by
  have h27127 := mem_27127_of_mem_16381 hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783
    hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have hcore := core_subset hP hzP E hm4 hm (by omega) h127 h421 h3391 h8191
  have hlarge := Finset.insert_subset h53887
    (Finset.insert_subset h16381 (Finset.insert_subset h27127 hcore))
  intro p hp hpn
  exact Nat.succ_le_of_lt
    (lower_prod_cutoff (cutoff := 37049) hP (by norm_num) E hlarge
      (by norm_num [core8191, Finset.prod_insert]) p hp hpn)

/-- The large incomplete 3391 cores with 16381 require both 27127 and 53887. -/
theorem large_h2_3391_incomplete_cores_with_16381_requires_53887 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd16381 : 16381 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    8191 ∣ n ∧ 27127 ∣ n ∧ 53887 ∣ n := by
  obtain ⟨h8191, hn13567, h27127⟩ :=
    large_h2_3391_incomplete_cores_require_27127 h hS he h4 ha hd3391 hBase hAbsent
  have hn43783 : ¬ 43783 ∣ n := fun hd43783 =>
    large_h2_3391_incomplete_cores_not_both_16381_43783 h hS he h4 ha hd3391 hBase hAbsent
      ⟨hd16381, hd43783⟩
  exact ⟨h8191, h27127, large_h2_8191_16381_without_13567_43783_requires_53887
    h hS he h4 ha hd3391 h8191 hd16381 hn13567 hn43783⟩

end OMA.Erdos1052Z53With421.Branch8191
