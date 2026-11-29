import Erdos1052H2Z53Source127With16381
import Erdos1052H2Z53SuppliersWith16381
import Erdos1052H2Z53Required53887With16381
import Erdos1052H2Z53Without107773FurtherSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z53With421.Branch6781 (supplier_430783_arithmetic_lower)
open OMA.Erdos1052Z53With421.Branch6781.Source53887 (supplier_53887_cutoff_of_mem_6781)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le lower_kill)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private ratio weight weightThree weightThree_bounds b127 b16381 b8191Three b3391Near
  b27127 b131071 leafExceptions leafTail leaf_cap_for_weight
  core_subset mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

private def b176383 : ℚ := (176384 / 176383) * ratio 179205127
private def b107773 : ℚ := (107774 / 107773) * ratio 605468713

private def b13BySource (has176383 : Bool) : ℚ :=
  (14 / 13) * (if has176383 then b176383 else ratio 570829)

private def b7BySource (has176383 : Bool) : ℚ := (8 / 7) * b13BySource has176383

private def b53887BySource (has107773 : Bool) : ℚ :=
  (53888 / 53887) * (if has107773 then b107773 else ratio 3448767)

private def b421BySource (has107773 : Bool) : ℚ := (422 / 421) * b53887BySource has107773

private def b211BySource (has107773 : Bool) : ℚ := (212 / 211) * b421BySource has107773

private def b524287Even : ℚ := (524288 / 524287) * ratio 1048573

private def b127Far : ℚ := (128 / 127) * ratio 4160773

private def b430783 : ℚ := (430784 / 430783) * ratio 12923489

private def b127Via430783 : ℚ := (128 / 127) * b430783

private def weightBySource (has107773 has176383 omit524287 via430783 : Bool) (p : ℕ) : ℚ :=
  if p = 7 then b7BySource has176383 else if p = 13 then b13BySource has176383 else
  if p = 211 then b211BySource has107773 else if p = 421 then b421BySource has107773 else
  if p = 3391 then b3391Near else if p = 27127 then b27127 else
  if p = 53887 then b53887BySource has107773 else
  if p = 107773 then b107773 else if p = 176383 then b176383 else
  if p = 127 then (if omit524287 then (if via430783 then b127Via430783 else b127Far) else b127)
  else if p = 430783 then (if via430783 then b430783 else ratio p)
  else if p = 1438207 then (if via430783 && has176383 then 1 else ratio p) else
  if p = 131071 then (if has107773 && !omit524287 then 1 else b131071) else
  if p = 524287 then (if omit524287 then 1 else b524287Even) else weightThree p

private theorem weightBySource_bounds (has107773 has176383 omit524287 via430783 : Bool) {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h13567 : p ≠ 13567)
    (h131071 : (has107773 && !omit524287) = true → p ≠ 131071)
    (h524287 : omit524287 = true → p ≠ 524287)
    (h1438207 : (via430783 && has176383) = true → p ≠ 1438207) :
    1 + 1 / (p : ℚ) ≤ weightBySource has107773 has176383 omit524287 via430783 p ∧ weightBySource has107773 has176383 omit524287 via430783 p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; cases has176383 <;> norm_num [weightBySource, b7BySource, b13BySource, b176383, ratio]
  by_cases h13 : p = 13
  · subst p; cases has176383 <;> norm_num [weightBySource, b13BySource, b176383, ratio]
  by_cases h211 : p = 211
  · subst p; cases has107773 <;>
      norm_num [weightBySource, b211BySource, b421BySource, b53887BySource, b107773, ratio]
  by_cases h421 : p = 421
  · subst p; cases has107773 <;> norm_num [weightBySource, b421BySource, b53887BySource, b107773, ratio]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightBySource, b3391Near, b27127, ratio]
  by_cases h27127 : p = 27127
  · subst p; norm_num [weightBySource, b27127, ratio]
  by_cases h53887 : p = 53887
  · subst p; cases has107773 <;> norm_num [weightBySource, b53887BySource, b107773, ratio]
  by_cases h107773 : p = 107773
  · subst p; norm_num [weightBySource, b107773, ratio]
  by_cases h176383 : p = 176383
  · subst p; norm_num [weightBySource, b176383, ratio]
  by_cases hp127 : p = 127
  · subst p; cases omit524287 <;> cases via430783 <;>
      norm_num [weightBySource, b127Far, b127, b127Via430783, b430783, ratio]
  by_cases hp430783 : p = 430783
  · subst p; cases via430783 <;> norm_num [weightBySource, b430783, ratio]
  by_cases hp1438207 : p = 1438207
  · subst p
    by_cases hb : (via430783 && has176383) = true
    · exact (h1438207 hb rfl).elim
    · have hf := Bool.eq_false_iff.mpr hb
      norm_num [weightBySource, ratio, hf]
  by_cases hp131071 : p = 131071
  · subst p
    by_cases hb : (has107773 && !omit524287) = true
    · exact (h131071 hb rfl).elim
    · have hf := Bool.eq_false_iff.mpr hb
      norm_num [weightBySource, b131071, ratio, hf]
  by_cases hp524287 : p = 524287
  · subst p
    by_cases hb : omit524287 = true
    · exact (h524287 hb rfl).elim
    · have hf := Bool.eq_false_iff.mpr hb
      norm_num [weightBySource, b524287Even, ratio, hf]
  simpa only [weightBySource, if_neg h7, if_neg h13, if_neg h211, if_neg h421, if_neg h3391,
    if_neg h27127, if_neg h53887, if_neg h107773, if_neg h176383, if_neg hp127, if_neg hp430783, if_neg hp1438207, if_neg hp131071, if_neg hp524287]
    using weightThree_bounds hp h31 h13567

private theorem mersenne_weights_by_source (has107773 has176383 omit524287 via430783 : Bool) :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightBySource has107773 has176383 omit524287 via430783 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [weightBySource, weightThree, weight]
  · cases has176383 <;> norm_num [weightBySource, b7BySource, b13BySource, b176383, ratio]
  · norm_num [weightBySource, weightThree, weight]
  · cases omit524287 <;> cases via430783 <;>
      norm_num [weightBySource, b127Far, b127, b127Via430783, b430783, ratio]
  · norm_num [weightBySource, weightThree, b8191Three, b16381, ratio]
  · cases has107773 <;> cases omit524287 <;> norm_num [weightBySource, b131071, ratio]
  · cases omit524287 <;> norm_num [weightBySource, b524287Even, ratio]

private theorem leaf_weights_by_source (has107773 has176383 omit524287 via430783 : Bool) :
    ∀ p ∈ leafExceptions, 1 ≤ weightBySource has107773 has176383 omit524287 via430783 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · cases has107773 <;>
      norm_num [weightBySource, b211BySource, b421BySource, b53887BySource, b107773, ratio]
  · norm_num [weightBySource, b3391Near, b27127, ratio]
  · norm_num [weightBySource, weightThree, weight]
  · cases via430783 <;> cases has176383 <;> norm_num [weightBySource, ratio]

private theorem products_by_source_lt_two (has107773 has176383 omit524287 via430783 : Bool)
    (hvia : via430783 = true → omit524287 = true) :
    (1 + 1 / (2 : ℚ) ^ 22) *
      (((1 + 53 ^ (if via430783 && has176383 then 5 else 4) : ℕ) : ℚ) /
        ((53 ^ (if via430783 && has176383 then 5 else 4) : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weightBySource has107773 has176383 omit524287 via430783 p) *
        (536870912 / 536870911)) *
      ((∏ p ∈ leafExceptions, weightBySource has107773 has176383 omit524287 via430783 p) * leafTail)) < 2 := by
  cases has107773 <;> cases has176383 <;> cases omit524287 <;> cases via430783 <;>
    first
    | exact Bool.noConfusion (hvia rfl)
    | norm_num [mersenneExceptions, leafExceptions, Finset.prod_insert,
        weightBySource, weightThree, weight, ratio, b7BySource, b13BySource, b176383, b127Far,
        b127, b127Via430783, b430783, b8191Three, b16381, b131071, b524287Even,
        b211BySource, b421BySource, b53887BySource, b107773, b3391Near, b27127, leafTail]

set_option maxHeartbeats 3500000 in
private theorem impossible_balance_with_missing_divisor {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (has107773 has176383 omit524287 via430783 : Bool) (h107773P : has107773 = true ↔ 107773 ∈ P)
    (h176383P : has176383 = true ↔ 176383 ∈ P)
    (hn131071 : (has107773 && !omit524287) = true → 131071 ∉ P)
    (hn524287 : omit524287 = true → 524287 ∉ P)
    (hvia : via430783 = true → omit524287 = true)
    (h430783P : via430783 = true → 430783 ∈ P)
    (hn430783 : omit524287 = true → via430783 = false → 430783 ∉ P)
    (hn1438207 : (via430783 && has176383) = true → 1438207 ∉ P)
    (he5 : (via430783 && has176383) = true → 5 ≤ e) : False := by
  classical
  have h27127P := mem_27127_of_mem_16381 hP hzP E hm4 hm he h127P h421P h3391P h8191P
    h16381P hn13567
  have h53887P := mem_53887_of_mem_8191_16381_without_13567_43783
    hP hzP E hm4 hm he h127P h421P h3391P h8191P h16381P hn13567 hn43783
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightBySource has107773 has176383 omit524287 via430783 p ∧ weightBySource has107773 has176383 omit524287 via430783 p ≤ ratio p :=
    fun p hp => weightBySource_bounds has107773 has176383 omit524287 via430783 (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
      (fun hb h => hn131071 hb (h ▸ hp)) (fun hb h => hn524287 hb (h ▸ hp))
      (fun hb h => hn1438207 hb (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightBySource has107773 has176383 omit524287 via430783 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightBySource has107773 has176383 omit524287 via430783 p ≤ weightBySource has107773 has176383 omit524287 via430783 c := by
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
      by_cases hb : has176383 = true
      · rw [F3 13 (by norm_num) (by decide) (by decide) p hp 176383
          (h176383P.mp hb) hd (by decide)]
        norm_num [weightBySource, b13BySource, hb]
      · have hf := Bool.eq_false_iff.mpr hb
        have hfar := (supplier_13_eq_or_ge_570829_of_mem_16381_27127 hP hzP E hm4 hm he3
          h127P h421P h3391P h8191P h16381P h27127P hn43783 hp hd).resolve_left
          (fun h => hb (h176383P.mpr (h ▸ hp)))
        exact far_step (c := 13) (N := 570829) (by decide) hfar hwp
          (by norm_num [weightBySource, b13BySource, ratio, hf])
    by_cases h127 : c = 127
    · subst c
      by_cases hb : omit524287 = true
      · by_cases hv : via430783 = true
        · rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 (h430783P hv) hd (by decide)]
          norm_num [weightBySource, b127Via430783, hb, hv]
        · have hf := Bool.eq_false_iff.mpr hv
          have hfar := (supplier_127_cutoff_with_16381 hP hzP E hm4 hm he h127P h421P
            h3391P h8191P h16381P hn13567 hn43783 hp hd).resolve_left
            (fun h => hn430783 hb hf (h ▸ hp))
          exact far_step (c := 127) (N := 4160773) (by decide) hfar hwp
            (by norm_num [weightBySource, b127Far, ratio, hb, hf])
      · have hf := Bool.eq_false_iff.mpr hb
        rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
        · exact (hn3301 hp).elim
        · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
            (by norm_num [weightBySource, b127, ratio, hf])
    by_cases h430783 : c = 430783
    · subst c
      by_cases hv : via430783 = true
      · have hfar := supplier_430783_arithmetic_lower (hP p hp).1 (hP p hp).2 hd
        exact far_step (c := 430783) (N := 12923489) (by decide) hfar hwp
          (by norm_num [weightBySource, b430783, ratio, hv])
      · have hf := Bool.eq_false_iff.mpr hv
        exact (hne (by simp [weightBySource, hf])).elim
    by_cases h1438207 : c = 1438207
    · subst c
      by_cases hv : (via430783 && has176383) = true
      · exact (hn1438207 hv hc).elim
      · have hf := Bool.eq_false_iff.mpr hv
        exact (hne (by simp [weightBySource, hf])).elim
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightBySource, b211BySource]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [weightBySource, b421BySource]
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
      by_cases hb : has107773 = true
      · rw [F3 53887 (by norm_num) (by decide) (by decide) p hp 107773
          (h107773P.mp hb) hd (by decide)]
        norm_num [weightBySource, b53887BySource, hb]
      · have hf := Bool.eq_false_iff.mpr hb
        have hfar := (supplier_53887_cutoff_of_mem_6781 hP hzP E hm4 hm he hp hd).resolve_left
          (fun h => hb (h107773P.mpr (h ▸ hp)))
        exact far_step (c := 53887) (N := 3448767) (by decide) hfar hwp
          (by norm_num [weightBySource, b53887BySource, ratio, hf])
    by_cases h107773 : c = 107773
    · subst c
      have hfar := (supplier_107773_cutoff_with_8191 hP hzP E hm4 hm he3 h127P h421P h3391P
        h8191P h53887P hp hd).resolve_left (fun h => by
          rw [h] at hmin
          exact (by decide : ¬ (107773 : ℕ) ≤ 13)
            (hmin 13 (by norm_num) (by decide) (by decide) (by decide)))
      exact far_step (c := 107773) (N := 605468713) (by decide) hfar hwp
        (by norm_num [weightBySource, b107773, ratio])
    by_cases h176383 : c = 176383
    · subst c
      have hfar := supplier_176383_ge_179205127_with_8191 hP hzP E hm4 hm he3 h127P h421P
        h3391P h8191P h53887P hc hp hd
      exact far_step (c := 176383) (N := 179205127) (by decide) hfar hwp
        (by norm_num [weightBySource, b176383, ratio])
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
      by_cases hb : (has107773 && !omit524287) = true
      · exact (hn131071 hb hc).elim
      have hf := Bool.eq_false_iff.mpr hb
      have hfar := supplier_131071_ge_4194271 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightBySource, b131071, ratio, hf])
    by_cases h524287 : c = 524287
    · subst c
      by_cases hb : omit524287 = true
      · exact (hn524287 hb hc).elim
      have hf := Bool.eq_false_iff.mpr hb
      have hpodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
      have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
      obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := by clear * - hk; omega
      have hkeven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
      have hk2 := Nat.le_of_dvd hkpos hkeven
      have hfar : 1048573 ≤ p := by clear * - hk hk2; omega
      exact far_step (c := 524287) (N := 1048573) (by decide) hfar hwp
        (by norm_num [weightBySource, b524287Even, ratio, hf])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weightBySource, weightThree, weight, h7, h13, h211, h421, h3391,
      h27127, h53887, h107773, h176383, h430783, h1438207, h131071, h524287, h3, h5, h127, h8191, h16381, h31, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weightBySource has107773 has176383 omit524287 via430783) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightBySource has107773 has176383 omit524287 via430783 x ∧ weightBySource has107773 has176383 omit524287 via430783 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightBySource has107773 has176383 omit524287 via430783 p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightBySource has107773 has176383 omit524287 via430783 p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightBySource has107773 has176383 omit524287 via430783 x ≤ C := by
    apply mersenne_product_sharp (weightBySource has107773 has176383 omit524287 via430783)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_weights_by_source has107773 has176383 omit524287 via430783
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightBySource has107773 has176383 omit524287 via430783 x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_weights_by_source has107773 has176383 omit524287 via430783
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (mersenne_weights_by_source has107773 has176383 omit524287 via430783 p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (leaf_weights_by_source has107773 has176383 omit524287 via430783 p hp))
    (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightBySource has107773 has176383 omit524287 via430783 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have heMin : (if via430783 && has176383 then 5 else 4) ≤ e := by
    by_cases hb : (via430783 && has176383) = true
    · simpa [hb] using he5 hb
    · simpa [Bool.eq_false_iff.mpr hb] using he
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) heMin)
    hC0 hD0 (le_refl D) (products_by_source_lt_two has107773 has176383 omit524287 via430783 hvia)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The large 16381 branch forces both 107773 and the Mersenne divisor 131071. -/
theorem mem_107773_and_131071_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    107773 ∈ P ∧ 131071 ∈ P := by
  have h107773 : 107773 ∈ P := by
    by_contra hn107773
    exact impossible_balance_with_missing_divisor hP hzP E hm4 hm he
      h127 h421 h3391 h8191 h16381 hn13567 hn43783 false (decide (176383 ∈ P)) false false
      (by simp [hn107773]) (by simp) (fun h => Bool.noConfusion h)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (fun h _ => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
  refine ⟨h107773, ?_⟩
  by_contra hn131071
  exact impossible_balance_with_missing_divisor hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783 true (decide (176383 ∈ P)) false false
    (by simp [h107773]) (by simp) (fun _ => hn131071)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    (fun h _ => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- In the large 16381 branch, both 107773 and 131071 divide the original integer. -/
theorem large_h2_8191_16381_requires_107773_and_131071 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hd16381 : 16381 ∣ n) (hn13567 : ¬ 13567 ∣ n) (hn43783 : ¬ 43783 ∣ n) :
    107773 ∣ n ∧ 131071 ∣ n := by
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
  obtain ⟨h107773, h131071⟩ := mem_107773_and_131071_with_16381
    hP hzP E h4 hm he4 h127 h421 h3391 h8191 h16381 h13567P h43783P
  exact ⟨dvd_of_mem_prime_filter h107773, dvd_of_mem_prime_filter h131071⟩

/-- The two additional divisors are forced under the incomplete-core hypotheses. -/
theorem large_h2_3391_incomplete_cores_with_16381_requires_107773_and_131071 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd16381 : 16381 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    107773 ∣ n ∧ 131071 ∣ n := by
  obtain ⟨h8191, hn13567, _⟩ :=
    large_h2_3391_incomplete_cores_require_27127 h hS he h4 ha hd3391 hBase hAbsent
  have hn43783 : ¬ 43783 ∣ n := fun hd43783 =>
    large_h2_3391_incomplete_cores_not_both_16381_43783 h hS he h4 ha hd3391 hBase hAbsent
      ⟨hd16381, hd43783⟩
  exact large_h2_8191_16381_requires_107773_and_131071 h hS he h4 ha hd3391 h8191
    hd16381 hn13567 hn43783

/-- The enlarged set of forced simple primes in the 16381 branch. -/
def coreWith107773And131071 : Finset ℕ :=
  insert 131071 (insert 107773 (insert 53887 (insert 16381 (insert 27127 core8191))))

private theorem coreWith107773And131071_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    coreWith107773And131071 ⊆ P := by
  obtain ⟨h107773, h131071⟩ := mem_107773_and_131071_with_16381 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have h27127 := mem_27127_of_mem_16381 hP hzP E hm4 hm he h127 h421 h3391 h8191 h16381 hn13567
  have h53887 := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  exact Finset.insert_subset h131071
    (Finset.insert_subset h107773 (Finset.insert_subset h53887 (Finset.insert_subset h16381
      (Finset.insert_subset h27127 (core_subset hP hzP E hm4 hm (by omega) h127 h421 h3391 h8191)))))

/-- The enlarged 16381 core improves the cutoff for every additional simple prime. -/
theorem additional_prime_cutoffs_with_16381_107773_131071 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    (∀ p ∈ P, p ∉ coreWith107773And131071 → 99184 ≤ p) ∧
    (176383 ∈ P → ∀ p ∈ P, p ∉ insert 176383 coreWith107773And131071 → 226616 ≤ p) := by
  have hC := coreWith107773And131071_subset hP hzP E hm4 hm he h127 h421 h3391 h8191
    h16381 hn13567 hn43783
  have solve {S : Finset ℕ} {b : ℕ} (hS : S ⊆ P)
      (hnum : (2 : ℚ) ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
      ∀ p ∈ P, p ∉ S → b + 1 ≤ p :=
    fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hS hnum p hp hn)
  refine ⟨solve (b := 99183) hC (by norm_num [coreWith107773And131071, core8191, Finset.prod_insert]), ?_⟩
  intro h176383
  exact solve (b := 226615) (Finset.insert_subset h176383 hC)
    (by norm_num [coreWith107773And131071, core8191, Finset.prod_insert])

/-- The 16381 branch requires the small source of 127 or the second Mersenne divisor. -/
theorem mem_430783_or_524287_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    430783 ∈ P ∨ 524287 ∈ P := by
  have h107773 := (mem_107773_and_131071_with_16381 hP hzP E hm4 hm he h127 h421 h3391
    h8191 h16381 hn13567 hn43783).1
  by_contra! hn
  exact impossible_balance_with_missing_divisor hP hzP E hm4 hm he h127 h421 h3391 h8191
    h16381 hn13567 hn43783 true (decide (176383 ∈ P)) true false
    (by simp [h107773]) (by simp) (fun h => Bool.noConfusion h) (fun _ => hn.2)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun _ _ => hn.1)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- In the 16381 branch, 524287 is forced if 176383 is absent. -/
theorem mem_524287_with_16381_of_no_176383 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (hn176383 : 176383 ∉ P) : 524287 ∈ P := by
  by_contra hn524287
  have h430783 := (mem_430783_or_524287_with_16381 hP hzP E hm4 hm he h127 h421 h3391 h8191
    h16381 hn13567 hn43783).resolve_right hn524287
  have h107773 := (mem_107773_and_131071_with_16381 hP hzP E hm4 hm he h127 h421 h3391
    h8191 h16381 hn13567 hn43783).1
  exact impossible_balance_with_missing_divisor hP hzP E hm4 hm he h127 h421 h3391 h8191
    h16381 hn13567 hn43783 true false true true
    (by simp [h107773]) (by simp [hn176383]) (fun h => Bool.noConfusion h) (fun _ => hn524287)
    (fun _ => rfl) (fun _ => h430783) (fun _ h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)

/-- Omitting 524287 forces 430783, 176383 and 1438207 together. -/
theorem mem_176383_430783_1438207_with_16381_of_no_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (hn524287 : 524287 ∉ P) :
    176383 ∈ P ∧ 430783 ∈ P ∧ 1438207 ∈ P ∧ ¬ 3 ∣ m / 2 := by
  have he4 : 4 ≤ e := (by decide : 4 ≤ 5).trans he
  have h176383 : 176383 ∈ P := by
    by_contra hn176383
    exact hn524287 (mem_524287_with_16381_of_no_176383 hP hzP E hm4 hm he4
      h127 h421 h3391 h8191 h16381 hn13567 hn43783 hn176383)
  have h430783 := (mem_430783_or_524287_with_16381 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567 hn43783).resolve_right hn524287
  refine ⟨h176383, h430783, ?_, three_not_dvd_half_of_supplier_13 hP E hm4 h176383 (by decide)⟩
  by_contra hn1438207
  have h107773 := (mem_107773_and_131071_with_16381 hP hzP E hm4 hm he4
    h127 h421 h3391 h8191 h16381 hn13567 hn43783).1
  exact impossible_balance_with_missing_divisor hP hzP E hm4 hm he4 h127 h421 h3391 h8191
    h16381 hn13567 hn43783 true true true true
    (by simp [h107773]) (by simp [h176383]) (fun h => Bool.noConfusion h) (fun _ => hn524287)
    (fun _ => rfl) (fun _ => h430783) (fun _ h => Bool.noConfusion h)
    (fun _ => hn1438207) (fun _ => he)

/-- With 176383 and 430783 present, the two options 524287 and 1438207 are incompatible. -/
theorem not_both_524287_and_1438207_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) :
    ¬ (524287 ∈ P ∧ 1438207 ∈ P) := by
  rintro ⟨h524287, h1438207⟩
  have hC := coreWith107773And131071_subset hP hzP E hm4 hm he h127 h421 h3391 h8191
    h16381 hn13567 hn43783
  have hD := Finset.insert_subset h1438207 (Finset.insert_subset h524287
    (Finset.insert_subset h430783 (Finset.insert_subset h176383 hC)))
  exact lower_kill hP (by norm_num) E hD
    (by norm_num [coreWith107773And131071, core8191, Finset.prod_insert])

/-- The two alternatives have different cutoffs for primes outside their enlarged cores. -/
theorem additional_prime_cutoffs_with_16381_176383_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P)
    (h176383 : 176383 ∈ P) (h430783 : 430783 ∈ P) :
    let C := insert 430783 (insert 176383 coreWith107773And131071)
    (524287 ∈ P → ∀ p ∈ P, p ∉ insert 524287 C → 5433181 ≤ p) ∧
    (1438207 ∈ P → ∀ p ∈ P, p ∉ insert 1438207 C → 716284 ≤ p) := by
  let C := insert 430783 (insert 176383 coreWith107773And131071)
  have hC := coreWith107773And131071_subset hP hzP E hm4 hm he h127 h421 h3391 h8191
    h16381 hn13567 hn43783
  have hD : C ⊆ P := Finset.insert_subset h430783 (Finset.insert_subset h176383 hC)
  have solve {S : Finset ℕ} {b : ℕ} (hS : S ⊆ P)
      (hnum : (2 : ℚ) ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
      ∀ p ∈ P, p ∉ S → b + 1 ≤ p :=
    fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hS hnum p hp hn)
  constructor
  · intro h524287
    exact solve (b := 5433180) (Finset.insert_subset h524287 hD)
      (by norm_num [C, coreWith107773And131071, core8191, Finset.prod_insert])
  · intro h1438207
    exact solve (b := 716283) (Finset.insert_subset h1438207 hD)
      (by norm_num [C, coreWith107773And131071, core8191, Finset.prod_insert])

/-- The large incomplete 3391 cores containing 16381 satisfy the refined divisibility split. -/
theorem large_h2_3391_incomplete_cores_with_16381_refined_split {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd16381 : 16381 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    524287 ∣ n ∨ (176383 ∣ n ∧ 430783 ∣ n ∧ 1438207 ∣ n ∧ ¬ 3 ∣ padicValNat 2 n / 2) := by
  by_cases h524287 : 524287 ∣ n
  · exact Or.inl h524287
  right
  obtain ⟨h8191, hn13567, _⟩ :=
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
  have h3391P := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191P := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) h8191
  have h16381P := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨h176383, h430783, h1438207, h3⟩ := mem_176383_430783_1438207_with_16381_of_no_524287
    hP hzP E h4 (Nat.succ_le_of_lt ha) ((by decide : 5 ≤ 32).trans he32)
    h127 h421 h3391P h8191P h16381P
    (fun hp => hn13567 (dvd_of_mem_prime_filter hp))
    (fun hp => hn43783 (dvd_of_mem_prime_filter hp))
    (fun hp => h524287 (dvd_of_mem_prime_filter hp))
  exact ⟨dvd_of_mem_prime_filter h176383, dvd_of_mem_prime_filter h430783,
    dvd_of_mem_prime_filter h1438207, h3⟩

end OMA.Erdos1052Z53With421.Branch8191
