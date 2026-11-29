import Erdos1052H2Z53No524287SupplierBounds
import Erdos1052H2Z53Source1438207With16381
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

open private ratio weight weightThree b16381 b8191Three leafExceptions leafTail leaf_cap_for_weight
  mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781
open private weightBySource weightBySource_bounds b176383 b107773 b13BySource b7BySource
  b53887BySource b421BySource b211BySource coreWith107773And131071_subset
  from Erdos1052H2Z53Required107773With16381

private def b27127Cut : ℚ := (27128 / 27127) * ratio 888734773
private def b3391Cut : ℚ := (3392 / 3391) * b27127Cut
private def b430783Cut : ℚ := (430784 / 430783) * ratio 882243583
private def b127Cut : ℚ := (128 / 127) * b430783Cut
private def b1438207Cut : ℚ := (1438208 / 1438207) * ratio 304899883
private def b4194271Cut : ℚ := (4194272 / 4194271) * ratio 33554167

private def b131071Cut (has4194271 : Bool) : ℚ :=
  (131072 / 131071) * (if has4194271 then b4194271Cut else ratio 67108351)

/- Keep the known chains through 176383 and 107773, and sharpen the weight
of the 53-leaf 1438207 and the suppliers accounted for by the larger core. -/
private def weightNo524287 (has4194271 : Bool) (p : ℕ) : ℚ :=
  if p = 127 then b127Cut else if p = 430783 then b430783Cut else
  if p = 3391 then b3391Cut else if p = 27127 then b27127Cut else
  if p = 1438207 then b1438207Cut else if p = 4194271 then b4194271Cut else
  if p = 131071 then b131071Cut has4194271 else weightBySource true true true true p

private theorem weightNo524287_bounds (has4194271 : Bool) {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h13567 : p ≠ 13567) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ weightNo524287 has4194271 p ∧ weightNo524287 has4194271 p ≤ ratio p := by
  by_cases h127 : p = 127
  · subst p; norm_num [weightNo524287, b127Cut, b430783Cut, ratio]
  by_cases h430783 : p = 430783
  · subst p; norm_num [weightNo524287, b430783Cut, ratio]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightNo524287, b3391Cut, b27127Cut, ratio]
  by_cases h27127 : p = 27127
  · subst p; norm_num [weightNo524287, b27127Cut, ratio]
  by_cases h1438207 : p = 1438207
  · subst p; norm_num [weightNo524287, b1438207Cut, ratio]
  by_cases h4194271 : p = 4194271
  · subst p; norm_num [weightNo524287, b4194271Cut, ratio]
  by_cases h131071 : p = 131071
  · subst p; cases has4194271 <;> norm_num [weightNo524287, b131071Cut, b4194271Cut, ratio]
  simpa only [weightNo524287, if_neg h127, if_neg h430783, if_neg h3391, if_neg h27127,
    if_neg h1438207, if_neg h4194271, if_neg h131071]
    using weightBySource_bounds true true true true hp h31 h13567
      (fun h => Bool.noConfusion h) (fun _ => h524287) (fun _ => h1438207)

private theorem mersenne_weights_no524287 (has4194271 : Bool) :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightNo524287 has4194271 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [weightNo524287, weightBySource, weightThree, weight]
  · norm_num [weightNo524287, weightBySource, b7BySource, b13BySource, b176383, ratio]
  · norm_num [weightNo524287, weightBySource, weightThree, weight]
  · norm_num [weightNo524287, b127Cut, b430783Cut, ratio]
  · norm_num [weightNo524287, weightBySource, weightThree, b8191Three, b16381, ratio]
  · cases has4194271 <;> norm_num [weightNo524287, b131071Cut, b4194271Cut, ratio]
  · norm_num [weightNo524287, weightBySource]

private theorem leaf_weights_no524287 (has4194271 : Bool) :
    ∀ p ∈ leafExceptions, 1 ≤ weightNo524287 has4194271 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · norm_num [weightNo524287, weightBySource, b211BySource, b421BySource,
      b53887BySource, b107773, ratio]
  · norm_num [weightNo524287, b3391Cut, b27127Cut, ratio]
  · norm_num [weightNo524287, weightBySource, weightThree, weight]
  · norm_num [weightNo524287, b1438207Cut, ratio]

private theorem products_no524287_lt_two (has4194271 : Bool) :
    (1 + 1 / (2 : ℚ) ^ 34) * (((1 + 53 ^ 5 : ℕ) : ℚ) / ((53 ^ 5 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weightNo524287 has4194271 p) * (536870912 / 536870911)) *
        ((∏ p ∈ leafExceptions, weightNo524287 has4194271 p) * leafTail)) < 2 := by
  cases has4194271 <;> norm_num [mersenneExceptions, leafExceptions, Finset.prod_insert,
    weightNo524287, weightBySource, weightThree, weight, ratio,
    b7BySource, b13BySource, b176383, b127Cut, b430783Cut, b8191Three, b16381,
    b131071Cut, b4194271Cut, b211BySource, b421BySource, b53887BySource, b107773,
    b3391Cut, b27127Cut, b1438207Cut, leafTail]

set_option maxHeartbeats 3500000 in
/-- The sharpened balance closes the large 16381 branch without 524287. -/
theorem mem_524287_of_large_16381_branch {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    524287 ∈ P := by
  classical
  by_contra hn524287
  have he4 : 4 ≤ e := (by decide : 4 ≤ 5).trans he
  have he3 : 3 ≤ e := (by decide : 3 ≤ 5).trans he
  obtain ⟨h176383, h430783, _, _⟩ := mem_176383_430783_1438207_with_16381_of_no_524287
    hP hzP E hm4 hm he h127P h421P h3391P h8191P h16381P hn13567 hn43783 hn524287
  obtain ⟨hm34, h27127Cut, h430783Cut, h131071Cut⟩ := supplier_bounds_with_16381_without_524287
    hP hzP E hm4 hm he h127P h421P h3391P h8191P h16381P hn13567 hn43783 hn524287
  have h27127P := mem_27127_of_mem_16381 hP hzP E hm4 hm he4 h127P h421P h3391P
    h8191P h16381P hn13567
  have h53887P := mem_53887_of_mem_8191_16381_without_13567_43783 hP hzP E hm4 hm he4
    h127P h421P h3391P h8191P h16381P hn13567 hn43783
  have h107773P := (mem_107773_and_131071_with_16381 hP hzP E hm4 hm he4 h127P h421P
    h3391P h8191P h16381P hn13567 hn43783).1
  let has4194271 := decide (4194271 ∈ P)
  have h4194271P : has4194271 = true ↔ 4194271 ∈ P := by simp [has4194271]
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightNo524287 has4194271 p ∧
      weightNo524287 has4194271 p ≤ ratio p :=
    fun p hp => weightNo524287_bounds has4194271 (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp)) (fun h => hn524287 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightNo524287 has4194271 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightNo524287 has4194271 p ≤ weightNo524287 has4194271 c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightNo524287, weightBySource, weightThree, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightNo524287, weightBySource, b7BySource]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 176383 h176383 hd (by decide)]
      norm_num [weightNo524287, weightBySource, b13BySource]
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783 hd (by decide)]
      norm_num [weightNo524287, b127Cut]
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightNo524287, weightBySource, b211BySource]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [weightNo524287, weightBySource, b421BySource]
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 27127 h27127P hd (by decide)]
      norm_num [weightNo524287, b3391Cut]
    by_cases h27127 : c = 27127
    · subst c
      exact far_step (c := 27127) (N := 888734773) (by decide) (h27127Cut p hp hd) hwp
        (by norm_num [weightNo524287, b27127Cut, ratio])
    by_cases h53887 : c = 53887
    · subst c
      rw [F3 53887 (by norm_num) (by decide) (by decide) p hp 107773 h107773P hd (by decide)]
      norm_num [weightNo524287, weightBySource, b53887BySource]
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
        (by norm_num [weightNo524287, weightBySource, b107773, ratio])
    by_cases h176 : c = 176383
    · subst c
      have hfar := supplier_176383_ge_179205127_with_8191 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P h53887P h176383 hp hd
      exact far_step (c := 176383) (N := 179205127) (by decide) hfar hwp
        (by norm_num [weightNo524287, weightBySource, b176383, ratio])
    by_cases h430 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 882243583) (by decide) (h430783Cut p hp hd) hwp
        (by norm_num [weightNo524287, b430783Cut, ratio])
    by_cases h143 : c = 1438207
    · subst c
      have hfar : 304899883 ≤ p := by
        rcases supplier_1438207_cases_with_16381 hP hzP E hm4 hm he h127P h421P h3391P
          h8191P h16381P hn13567 hn43783 hn524287 hp hd with rfl | rfl | hf
        · exact le_rfl
        · decide
        · exact (by decide : 304899883 ≤ 94237075467).trans hf
      exact far_step (c := 1438207) (N := 304899883) (by decide) hfar hwp
        (by norm_num [weightNo524287, b1438207Cut, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [weightNo524287, weightBySource, weightThree, b8191Three]
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
        (by norm_num [weightNo524287, weightBySource, weightThree, b16381, ratio])
    by_cases h131071 : c = 131071
    · subst c
      by_cases hb : has4194271 = true
      · rw [F3 131071 (by norm_num) (by decide) (by decide)
          p hp 4194271 (h4194271P.mp hb) hd (by decide)]
        norm_num [weightNo524287, b131071Cut, hb]
      · have hf := Bool.eq_false_iff.mpr hb
        have hfar := (h131071Cut p hp hd).resolve_left (fun h => hb (h4194271P.mpr (h ▸ hp)))
        exact far_step (c := 131071) (N := 67108351) (by decide) hfar hwp
          (by norm_num [weightNo524287, b131071Cut, ratio, hf])
    by_cases h4194 : c = 4194271
    · subst c
      have hfar := supplier_4194271_arithmetic_lower (hP p hp).1 (hP p hp).2 hd
      exact far_step (c := 4194271) (N := 33554167) (by decide) hfar hwp
        (by norm_num [weightNo524287, b4194271Cut, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    have h524287 : c ≠ 524287 := fun h => hn524287 (h ▸ hc)
    exact (hne (by simp [weightNo524287, weightBySource, weightThree, weight, h3, h5, h7,
      h13, h127, h211, h421, h3391, h27127, h53887, h107773, h176, h430, h143,
      h8191, h16381, h131071, h4194, h31, h13567, h524287])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weightNo524287 has4194271) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightNo524287 has4194271 x ∧ weightNo524287 has4194271 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightNo524287 has4194271 p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightNo524287 has4194271 p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightNo524287 has4194271 x ≤ C := by
    apply mersenne_product_sharp (weightNo524287 has4194271)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_weights_no524287 has4194271
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightNo524287 has4194271 x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_weights_no524287 has4194271
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (mersenne_weights_no524287 has4194271 p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (leaf_weights_no524287 has4194271 p hp))
    (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightNo524287 has4194271 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm34 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) (products_no524287_lt_two has4194271)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- In the large 16381 branch, 524287 divides the original integer. -/
theorem large_h2_8191_16381_requires_524287 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hd16381 : 16381 ∣ n) (hn13567 : ¬ 13567 ∣ n) (hn43783 : ¬ 43783 ∣ n) :
    524287 ∣ n := by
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
  have he5 : 5 ≤ n.factorization 53 := (by decide : 5 ≤ 32).trans he32
  exact dvd_of_mem_prime_filter (mem_524287_of_large_16381_branch
    hP hzP E h4 hm he5 h127 h421 h3391 h8191 h16381 h13567P h43783P)

/-- Both Mersenne primes are forced in the large incomplete 3391 cores. -/
theorem large_h2_3391_incomplete_cores_require_both_mersenne {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n)
    (hBase : ∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n)
    (hAbsent : ∀ C ∈ ([{7, 13, 127, 211, 421, 3391, 6781, 13567},
      {7, 13, 127, 211, 421, 3391, 8191, 13567}] : List (Finset ℕ)),
      ∃ p ∈ C, ¬ p ∣ n) :
    8191 ∣ n ∧ 27127 ∣ n ∧ 131071 ∣ n ∧ 524287 ∣ n := by
  obtain ⟨h8191, hn13567, hcases⟩ :=
    large_h2_3391_with_incomplete_cores h hS he h4 ha hd3391 hBase hAbsent
  refine ⟨h8191, ?_⟩
  rcases hcases with h16381 | hrest
  · have hn43783 : ¬ 43783 ∣ n := fun hd43783 =>
      large_h2_3391_incomplete_cores_not_both_16381_43783 h hS he h4 ha hd3391 hBase hAbsent
        ⟨h16381, hd43783⟩
    exact ⟨large_h2_8191_16381_requires_27127 h hS he h4 ha hd3391 h8191 h16381 hn13567,
      (large_h2_8191_16381_requires_107773_and_131071 h hS he h4 ha hd3391 h8191 h16381
        hn13567 hn43783).2,
      large_h2_8191_16381_requires_524287 h hS he h4 ha hd3391 h8191 h16381 hn13567 hn43783⟩
  · exact hrest

/-- The forced 524287 divisor raises the cutoff for simple primes outside the 16381 core. -/
theorem additional_prime_ge_122326_with_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 5 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h16381 : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    ∀ p ∈ P, p ∉ insert 524287 coreWith107773And131071 → 122326 ≤ p := by
  have hC := coreWith107773And131071_subset hP hzP E hm4 hm ((by decide : 4 ≤ 5).trans he)
    h127 h421 h3391 h8191 h16381 hn13567 hn43783
  have h524287 := mem_524287_of_large_16381_branch hP hzP E hm4 hm he h127 h421 h3391
    h8191 h16381 hn13567 hn43783
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 122325)
    hP (by norm_num) E (Finset.insert_subset h524287 hC)
    (by norm_num [coreWith107773And131071, core8191, Finset.prod_insert]) p hp hn)

end OMA.Erdos1052Z53With421.Branch8191
