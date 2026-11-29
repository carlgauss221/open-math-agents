import Erdos1052H2Z53Complete8191Suppliers
import Erdos1052H2Z53RefinedLeafCap
import Erdos1052H2Z53Without107773FurtherSuppliers
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z53With421.Branch6781 (supplier_430783_arithmetic_lower)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private ratio leafExceptions b13Three b7Three b16381 b8191Three b3391Three
  core_subset mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

private def b13567 : ℚ := (13568 / 13567) * ratio 46019263
private def b421 : ℚ := (422 / 421) * ratio 862207
private def b211 : ℚ := (212 / 211) * b421
private def b430783 : ℚ := (430784 / 430783) * ratio 12923489
private def b127 (has430783 : Bool) : ℚ :=
  (128 / 127) * (if has430783 then b430783 else ratio 1500123)

private def completeWeight (has430783 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7Three else
  if p = 13 then b13Three else if p = 31 then 1 else
  if p = 127 then b127 has430783 else if p = 211 then b211 else if p = 421 then b421 else
  if p = 3391 then b3391Three else if p = 8191 then b8191Three else
  if p = 13567 then b13567 else if p = 16381 then b16381 else
  if p = 430783 then (if has430783 then b430783 else ratio p) else
  if p = 131071 then 1 else if p = 524287 then 1 else ratio p

private theorem completeWeight_bounds (has430783 : Bool) {p : ℕ}
    (hp : 2 ≤ p) (h31 : p ≠ 31) (h131071 : p ≠ 131071) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ completeWeight has430783 p ∧ completeWeight has430783 p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; norm_num [completeWeight, ratio]
  by_cases h5 : p = 5
  · subst p; norm_num [completeWeight, ratio]
  by_cases h7 : p = 7
  · subst p; norm_num [completeWeight, ratio, b7Three, b13Three]
  by_cases h13 : p = 13
  · subst p; norm_num [completeWeight, ratio, b13Three]
  by_cases h127 : p = 127
  · subst p; cases has430783 <;> norm_num [completeWeight, ratio, b127, b430783]
  by_cases h211 : p = 211
  · subst p; norm_num [completeWeight, ratio, b211, b421]
  by_cases h421 : p = 421
  · subst p; norm_num [completeWeight, ratio, b421]
  by_cases h3391 : p = 3391
  · subst p; norm_num [completeWeight, ratio, b3391Three]
  by_cases h8191 : p = 8191
  · subst p; norm_num [completeWeight, ratio, b8191Three, b16381]
  by_cases h13567 : p = 13567
  · subst p; norm_num [completeWeight, ratio, b13567]
  by_cases h16381 : p = 16381
  · subst p; norm_num [completeWeight, ratio, b16381]
  by_cases h430783 : p = 430783
  · subst p; cases has430783 <;> norm_num [completeWeight, ratio, b430783]
  simp only [completeWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191,
    if_neg h13567, if_neg h16381, if_neg h430783, if_neg h131071, if_neg h524287]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem complete_mersenne_weights (has430783 : Bool) :
    ∀ p ∈ mersenneExceptions, 1 ≤ completeWeight has430783 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases has430783 <;>
    norm_num [completeWeight, ratio, b7Three, b13Three, b127, b430783, b8191Three, b16381]

private theorem complete_leaf_weights (has430783 : Bool) :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ completeWeight has430783 p := by
  intro p hp
  simp only [refinedLeafExceptions, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [completeWeight, ratio, b211, b421, b3391Three, b13567]

private theorem complete_products_lt_two (has430783 : Bool) :
    (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, completeWeight has430783 p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, completeWeight has430783 p) * refinedLeafTail)) < 2 := by
  cases has430783 <;> norm_num [mersenneExceptions, refinedLeafExceptions, leafExceptions,
    Finset.prod_insert, completeWeight, ratio, b7Three, b13Three, b127, b430783,
    b8191Three, b16381, b211, b421, b3391Three, b13567, refinedLeafTail]

set_option maxHeartbeats 3500000 in
/-- In the complete 8191 core with 16381 and 3 dividing the half valuation,
exactly one of the two Mersenne primes belongs to P. -/
theorem exactly_one_mersenne_with_13567_16381_and_three {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) :
    (131071 ∈ P ∨ 524287 ∈ P) ∧ ¬ (131071 ∈ P ∧ 524287 ∈ P) := by
  classical
  have he3 : 3 ≤ e := by omega
  have hforbid := forbidden_extensions hP hzP E hm4 hm he3 h127P h421P h3391P h8191P h13567P h16381P
  refine ⟨?_, hforbid.2.2.2⟩
  by_contra! hn
  obtain ⟨hn131071, hn524287⟩ := hn
  let has430783 := decide (430783 ∈ P)
  have h430783P : has430783 = true ↔ 430783 ∈ P := by simp [has430783]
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ completeWeight has430783 p ∧ completeWeight has430783 p ≤ ratio p :=
    fun p hp => completeWeight_bounds has430783 (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn131071 (h ▸ hp)) (fun h => hn524287 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      completeWeight has430783 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * completeWeight has430783 p ≤ completeWeight has430783 c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [completeWeight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [completeWeight, b7Three]
    by_cases h13 : c = 13
    · subst c
      exact (three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3div).elim
    by_cases h127 : c = 127
    · subst c
      by_cases hb : has430783 = true
      · rw [F3 127 (by norm_num) (by decide) (by decide)
          p hp 430783 (h430783P.mp hb) hd (by decide)]
        norm_num [completeWeight, b127, hb]
      · have hfar := (supplier_127_cases_with_13567_16381_and_three hP hzP E hm4 hm he3 h3div
          h127P h421P h3391P h8191P h13567P h16381P hp hd).resolve_left
          (fun h => hb (h430783P.mpr (h ▸ hp)))
        exact far_step (c := 127) (N := 1500123) (by decide) hfar hwp
          (by norm_num [completeWeight, b127, ratio, Bool.eq_false_iff.mpr hb])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [completeWeight, b211]
    by_cases h421 : c = 421
    · subst c
      have hfar : 862207 ≤ p := by
        rcases supplier_421_cases_with_13567_16381 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P
          h13567P h16381P hp hd with rfl | hf
        · exact le_rfl
        · exact (by decide : 862207 ≤ 2855221).trans hf
      exact far_step (c := 421) (N := 862207) (by decide) hfar hwp (by norm_num [completeWeight, b421, ratio])
    by_cases h3391 : c = 3391
    · subst c
      have hfar := (supplier_3391_eq_or_ge_1736191 hP hzP E hm4 hm he3
        h127P h421P h3391P h8191P hp hd).resolve_left (fun h => hforbid.1 (h ▸ hp))
      exact far_step (c := 3391) (N := 1736191) (by decide) hfar hwp
        (by norm_num [completeWeight, b3391Three, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [completeWeight, b8191Three]
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_ge_46019263_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hp hd
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [completeWeight, b13567, ratio])
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp (by norm_num [completeWeight, b16381, ratio])
    by_cases h430783 : c = 430783
    · subst c
      have hb := h430783P.mpr hc
      have hfar := supplier_430783_arithmetic_lower (hP p hp).1 (hP p hp).2 hd
      exact far_step (c := 430783) (N := 12923489) (by decide) hfar hwp
        (by norm_num [completeWeight, b430783, ratio, hb])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    have h524287 : c ≠ 524287 := fun h => hn524287 (h ▸ hc)
    exact (hne (by simp [completeWeight, h3, h5, h7, h13, h31, h127, h211, h421, h3391,
      h8191, h13567, h16381, h430783, h131071, h524287])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (completeWeight has430783) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ completeWeight has430783 x ∧ completeWeight has430783 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, completeWeight has430783 p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, completeWeight has430783 p) * refinedLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), completeWeight has430783 x ≤ C := by
    apply mersenne_product_sharp (completeWeight has430783)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact complete_mersenne_weights has430783
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), completeWeight has430783 x ≤ D := by
    apply refined_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact complete_leaf_weights has430783
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (complete_mersenne_weights has430783 p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (complete_leaf_weights has430783 p hp))
    (by norm_num [refinedLeafTail])
  have hX : ∏ x ∈ L, completeWeight has430783 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) ((complete_products_lt_two has430783))
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- Both directions of the Mersenne split for the original integer in this part of H2. -/
theorem large_h2_8191_13567_16381_exactly_one_mersenne {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h3div : 3 ∣ padicValNat 2 n / 2)
    (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) (hd13567 : 13567 ∣ n) (hd16381 : 16381 ∣ n) :
    (131071 ∣ n ∨ 524287 ∣ n) ∧ ¬ (131071 ∣ n ∧ 524287 ∣ n) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hn => (Finset.mem_filter.mp hn).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have h13567 := mem_of_dvd 13567 (by norm_num) (by decide) (by decide) hd13567
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨hmersenne, hnBoth⟩ := exactly_one_mersenne_with_13567_16381_and_three hP hzP E h4
    (Nat.succ_le_of_lt ha) ((by decide : 4 ≤ 32).trans he32) h3div
    h127 h421 h3391 h8191 h13567 h16381
  refine ⟨hmersenne.imp dvd_of_mem_prime_filter dvd_of_mem_prime_filter, ?_⟩
  rintro ⟨h131071, h524287⟩
  exact hnBoth ⟨mem_of_dvd 131071 (by norm_num) (by decide) (by decide) h131071,
    mem_of_dvd 524287 (by norm_num) (by decide) (by decide) h524287⟩

/-- The 524287 alternative gives a larger cutoff for all further simple primes. -/
theorem additional_prime_ge_147111_with_13567_16381_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) (h524287 : 524287 ∈ P) :
    ∀ p ∈ P, p ∉ insert 524287 (insert 13567 (insert 16381 core8191)) → 147111 ≤ p := by
  have hC := core_subset hP hzP E hm4 hm he h127 h421 h3391 h8191
  have hD := Finset.insert_subset h524287 (Finset.insert_subset h13567 (Finset.insert_subset h16381 hC))
  intro p hp hn
  exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 147110) hP (by norm_num) E hD
    (by norm_num [core8191, Finset.prod_insert]) p hp hn)

end OMA.Erdos1052Z53With421.Branch8191
