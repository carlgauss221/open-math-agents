import Erdos1052H2Z53Source13With16381And27127
import Erdos1052H2Z53Source421With8191
import Erdos1052H2Z53Incomplete3391Cores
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

open private ratio weight weightThree weightThree_bounds b127 b16381 b8191Three b3391Near
  b27127 b131071 leafExceptions leafTail leaf_cap_for_weight
  core_subset mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

private def b13Without43783 : ℚ := (14 / 13) * ratio 176383
private def b7Without43783 : ℚ := (8 / 7) * b13Without43783
private def b421Without53887 : ℚ := (422 / 421) * ratio 862207
private def b211Without53887 : ℚ := (212 / 211) * b421Without53887
private def b524287Even : ℚ := (524288 / 524287) * ratio 1048573

private def weightWithout53887 (p : ℕ) : ℚ :=
  if p = 7 then b7Without43783 else if p = 13 then b13Without43783 else
  if p = 211 then b211Without53887 else if p = 421 then b421Without53887 else
  if p = 3391 then b3391Near else if p = 27127 then b27127 else
  if p = 131071 then b131071 else
  if p = 524287 then b524287Even else weightThree p

private theorem weightWithout53887_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h13567 : p ≠ 13567) :
    1 + 1 / (p : ℚ) ≤ weightWithout53887 p ∧ weightWithout53887 p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; norm_num [weightWithout53887, b7Without43783, b13Without43783, ratio]
  by_cases h13 : p = 13
  · subst p; norm_num [weightWithout53887, b13Without43783, ratio]
  by_cases h211 : p = 211
  · subst p; norm_num [weightWithout53887, b211Without53887, b421Without53887, ratio]
  by_cases h421 : p = 421
  · subst p; norm_num [weightWithout53887, b421Without53887, ratio]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightWithout53887, b3391Near, b27127, ratio]
  by_cases h27127 : p = 27127
  · subst p; norm_num [weightWithout53887, b27127, ratio]
  by_cases h131071 : p = 131071
  · subst p; norm_num [weightWithout53887, b131071, ratio]
  by_cases h524287 : p = 524287
  · subst p; norm_num [weightWithout53887, b524287Even, ratio]
  simpa only [weightWithout53887, if_neg h7, if_neg h13, if_neg h211, if_neg h421, if_neg h3391,
    if_neg h27127, if_neg h131071, if_neg h524287]
    using weightThree_bounds hp h31 h13567

private theorem without53887_mersenne_weights :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout53887 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout53887, weightThree, weight, ratio,
      b7Without43783, b13Without43783, b127, b8191Three, b16381, b131071, b524287Even]

private theorem without53887_leaf_weights :
    ∀ p ∈ leafExceptions, 1 ≤ weightWithout53887 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout53887, weightThree, weight, ratio,
      b211Without53887, b421Without53887, b3391Near, b27127]

private theorem without53887_products_lt_two :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, weightWithout53887 p) * (536870912 / 536870911)) *
      ((∏ p ∈ leafExceptions, weightWithout53887 p) * leafTail)) < 2 := by
  norm_num [mersenneExceptions, leafExceptions, Finset.prod_insert,
    weightWithout53887, weightThree, weight, ratio, b7Without43783, b13Without43783, b127, b8191Three,
    b16381, b131071, b524287Even, b211Without53887, b421Without53887, b3391Near, b27127, leafTail]

set_option maxHeartbeats 3500000 in
/-- In the large branch with 8191 and 16381, if 13567 and 43783 are absent,
the weighted balance forces 53887. -/
theorem mem_53887_of_mem_8191_16381_without_13567_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) (hn43783 : 43783 ∉ P) :
    53887 ∈ P := by
  classical
  by_contra hn53887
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout53887 p ∧ weightWithout53887 p ≤ ratio p :=
    fun p hp => weightWithout53887_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout53887 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightWithout53887 p ≤ weightWithout53887 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout53887, weightThree, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightWithout53887, b7Without43783]
    by_cases h13 : c = 13
    · subst c
      have hfar : 176383 ≤ p := by
        rcases supplier_13_eq_or_ge_570829_of_mem_16381_27127 hP hzP E hm4 hm he3
          h127P h421P h3391P h8191P h16381P h27127P hn43783 hp hd with rfl | hfar
        · exact le_rfl
        · exact (by decide : 176383 ≤ 570829).trans hfar
      exact far_step (c := 13) (N := 176383) (by decide) hfar hwp
        (by norm_num [weightWithout53887, b13Without43783, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [weightWithout53887, weightThree, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightWithout53887, b211Without53887]
    by_cases h421 : c = 421
    · subst c
      have hfar := supplier_421_kept_ge_862207_of_mem_8191 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P hn53887 hp hd hmin
      exact far_step (c := 421) (N := 862207) (by decide) hfar hwp
        (by norm_num [weightWithout53887, b421Without53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 27127 h27127P hd (by decide)]
      norm_num [weightWithout53887, b3391Near]
    by_cases h27127 : c = 27127
    · subst c
      have hfar := supplier_27127_ge_22840933 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 27127) (N := 22840933) (by decide) hfar hwp
        (by norm_num [weightWithout53887, b27127, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [weightWithout53887, weightThree, b8191Three, b16381]
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
        (by norm_num [weightWithout53887, weightThree, b16381, ratio])
    by_cases h131071 : c = 131071
    · subst c
      have hfar := supplier_131071_ge_4194271 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout53887, b131071, ratio])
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
        (by norm_num [weightWithout53887, b524287Even, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weightWithout53887, weightThree, weight, h7, h13, h211, h421, h3391,
      h27127, h131071, h524287, h3, h5, h127, h8191, h16381, h31, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout53887 hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout53887 x ∧ weightWithout53887 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightWithout53887 p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightWithout53887 p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout53887 x ≤ C := by
    apply mersenne_product_sharp weightWithout53887
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact without53887_mersenne_weights
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout53887 x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact without53887_leaf_weights
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (without53887_mersenne_weights p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (without53887_leaf_weights p hp))
    (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightWithout53887 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) without53887_products_lt_two
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- Divisibility by 53887 in the large 8191 and 16381 branch of the original integer. -/
theorem large_h2_8191_16381_without_13567_43783_requires_53887 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hd16381 : 16381 ∣ n) (hn13567 : ¬ 13567 ∣ n) (hn43783 : ¬ 43783 ∣ n) :
    53887 ∣ n := by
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
  exact dvd_of_mem_prime_filter (mem_53887_of_mem_8191_16381_without_13567_43783
    hP hzP E h4 (Nat.succ_le_of_lt ha) ((by decide : 4 ≤ 32).trans he32)
    h127 h421 h3391 h8191 h16381 (fun hp => hn13567 (dvd_of_mem_prime_filter hp))
    (fun hp => hn43783 (dvd_of_mem_prime_filter hp)))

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
