import Erdos1052H2Z53Complete524287Sources
import Erdos1052H2Z53Complete8191Source3391
import Erdos1052H2Z53Complete8191Source430783
import Erdos1052H2Z53Complete8191Source1048573
import Erdos1052H2Z53Complete8191FurtherSourceGaps
import Erdos1052H2Z53Without107773
import Erdos1052H2Z53RefinedLeafCap
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.Erdos1052Z53With421.Branch6781 (supplier_524287_cutoff)
open OMA.Erdos1052Z53With421.BranchAbundanceLower (three_not_dvd_half_of_supplier_13)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open private ratio leafExceptions b13Three b7Three b16381 b8191Three
  core_subset mem_prime_filter_of_dvd dvd_of_mem_prime_filter from Erdos1052H2Z53Without6781

private inductive MissingSources
  | missing430783
  | missing862207
  | missing1724413
  | missing16777183
  deriving DecidableEq

private def minimumExponent (missing : MissingSources) : ℕ :=
  if missing = .missing16777183 then 5 else 4

private def b13567 : ℚ := (13568 / 13567) * ratio 46019263
private def b1724413 : ℚ := (1724414 / 1724413) * ratio 1462302223
private def b862207 (missing : MissingSources) : ℚ :=
  if missing = .missing1724413 then (862208 / 862207) * ratio 219000577 else
  if missing = .missing16777183 then (862208 / 862207) * b1724413 else ratio 862207
private def b421 (missing : MissingSources) : ℚ :=
  (422 / 421) * (if missing = .missing862207 then ratio 2855221 else b862207 missing)
private def b211 (missing : MissingSources) : ℚ := (212 / 211) * b421 missing
private def b430783 : ℚ := (430784 / 430783) * ratio 5088839578
private def b127 (missing : MissingSources) : ℚ :=
  (128 / 127) * (if missing = .missing430783 then ratio 1500123 else b430783)
private def b1736191 : ℚ := (1736192 / 1736191) * ratio 222232447
private def b3391Large : ℚ := (3392 / 3391) * b1736191
private def b1048573 : ℚ := (1048574 / 1048573) * ratio 2147477503
private def b524 (missing : MissingSources) : ℚ :=
  (524288 / 524287) * (if missing = .missing862207 then b1048573 else
    if missing = .missing16777183 then ratio 1778381503 else ratio 16777183)

private def completeWeight (missing : MissingSources) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7Three else
  if p = 13 then b13Three else if p = 31 then 1 else
  if p = 127 then b127 missing else if p = 211 then b211 missing else if p = 421 then b421 missing else
  if p = 3391 then b3391Large else if p = 8191 then b8191Three else
  if p = 13567 then b13567 else if p = 16381 then b16381 else
  if p = 430783 then b430783 else if p = 862207 then b862207 missing else
  if p = 1048573 then b1048573 else if p = 1724413 then b1724413 else
  if p = 1736191 then b1736191 else
  if p = 131071 then 1 else if p = 524287 then b524 missing else ratio p

private theorem completeWeight_bounds (missing : MissingSources) {p : ℕ}
    (hp : 2 ≤ p) (h31 : p ≠ 31) (h131071 : p ≠ 131071) :
    1 + 1 / (p : ℚ) ≤ completeWeight missing p ∧ completeWeight missing p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; norm_num [completeWeight, ratio]
  by_cases h5 : p = 5
  · subst p; norm_num [completeWeight, ratio]
  by_cases h7 : p = 7
  · subst p; norm_num [completeWeight, ratio, b7Three, b13Three]
  by_cases h13 : p = 13
  · subst p; norm_num [completeWeight, ratio, b13Three]
  by_cases h127 : p = 127
  · subst p; cases missing <;> norm_num [completeWeight, ratio, b127, b430783] <;> simp <;> norm_num
  by_cases h211 : p = 211
  · subst p; cases missing <;> norm_num [completeWeight, ratio, b211, b421, b862207, b1724413] <;> simp <;> norm_num
  by_cases h421 : p = 421
  · subst p; cases missing <;> norm_num [completeWeight, ratio, b421, b862207, b1724413] <;> simp <;> norm_num
  by_cases h3391 : p = 3391
  · subst p; norm_num [completeWeight, ratio, b3391Large, b1736191]
  by_cases h8191 : p = 8191
  · subst p; norm_num [completeWeight, ratio, b8191Three, b16381]
  by_cases h13567 : p = 13567
  · subst p; norm_num [completeWeight, ratio, b13567]
  by_cases h16381 : p = 16381
  · subst p; norm_num [completeWeight, ratio, b16381]
  by_cases h430783 : p = 430783
  · subst p; norm_num [completeWeight, ratio, b430783]
  by_cases h862207 : p = 862207
  · subst p; cases missing <;> norm_num [completeWeight, ratio, b862207, b1724413] <;> simp <;> norm_num
  by_cases h1048573 : p = 1048573
  · subst p; norm_num [completeWeight, ratio, b1048573]
  by_cases h1724413 : p = 1724413
  · subst p; norm_num [completeWeight, ratio, b1724413]
  by_cases h1736191 : p = 1736191
  · subst p; norm_num [completeWeight, ratio, b1736191]
  by_cases h524287 : p = 524287
  · subst p; cases missing <;> norm_num [completeWeight, ratio, b524, b1048573] <;> simp <;> norm_num
  simp only [completeWeight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h211, if_neg h421, if_neg h3391, if_neg h8191,
    if_neg h13567, if_neg h16381, if_neg h430783, if_neg h862207, if_neg h1048573,
    if_neg h1724413, if_neg h1736191, if_neg h131071, if_neg h524287]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem complete_mersenne_weights (missing : MissingSources) :
    ∀ p ∈ mersenneExceptions, 1 ≤ completeWeight missing p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases missing <;>
    norm_num [completeWeight, ratio, b7Three, b13Three, b127, b430783, b8191Three, b16381, b524, b1048573] <;> simp <;> norm_num

private theorem complete_leaf_weights (missing : MissingSources) :
    ∀ p ∈ refinedLeafExceptions, 1 ≤ completeWeight missing p := by
  intro p hp
  simp only [refinedLeafExceptions, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases missing <;>
    norm_num [completeWeight, ratio, b211, b421, b862207, b1724413, b3391Large, b1736191, b13567] <;> simp <;> norm_num

private theorem complete_products_lt_two (missing : MissingSources) :
    (1 + 1 / (2 : ℚ) ^ 30) * (((1 + 53 ^ minimumExponent missing : ℕ) : ℚ) / ((53 ^ minimumExponent missing : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, completeWeight missing p) * (536870912 / 536870911)) *
        ((∏ p ∈ refinedLeafExceptions, completeWeight missing p) * refinedLeafTail)) < 2 := by
  cases missing <;> norm_num [mersenneExceptions, refinedLeafExceptions, leafExceptions,
    Finset.prod_insert, completeWeight, ratio, b7Three, b13Three, b127, b430783,
    b8191Three, b16381, b211, b421, b862207, b1724413, b3391Large, b1736191, b13567, b524, b1048573, minimumExponent, refinedLeafTail] <;> simp <;> norm_num

set_option maxHeartbeats 3500000 in
private theorem complete524287_balance_impossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (missing : MissingSources)
    (hn1048573 : missing ≠ .missing862207 → 1048573 ∉ P)
    (hn430783 : missing = .missing430783 → 430783 ∉ P)
    (hn862207 : missing = .missing862207 → 862207 ∉ P)
    (hn1724413 : missing = .missing1724413 → 1724413 ∉ P)
    (hn16777183 : missing = .missing16777183 → 16777183 ∉ P)
    (he5 : missing = .missing16777183 → 5 ≤ e) : False := by
  classical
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ completeWeight missing p ∧ completeWeight missing p ≤ ratio p :=
    fun p hp => completeWeight_bounds missing (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn131071 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      completeWeight missing c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * completeWeight missing p ≤ completeWeight missing c := by
    intro p hp c hc hd hmin hne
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
      have hs := supplier_127_cases_with_13567_16381_and_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P h16381P hp hd
      by_cases hb : missing = .missing430783
      · have hfar := hs.resolve_left (fun h => hn430783 hb (h ▸ hp))
        exact far_step (c := 127) (N := 1500123) (by decide) hfar hwp
          (by norm_num [completeWeight, b127, ratio, hb])
      · rcases hs with rfl | hfar
        · norm_num [completeWeight, b127, hb]
        · exact far_step (c := 127) (N := 1500123) (by decide) hfar hwp
            (by norm_num [completeWeight, b127, b430783, ratio, hb])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [completeWeight, b211]
    by_cases h421 : c = 421
    · subst c
      have hs := supplier_421_cases_with_13567_16381 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P
        h13567P h16381P hp hd
      by_cases hb : missing = .missing862207
      · have hfar := hs.resolve_left (fun h => hn862207 hb (h ▸ hp))
        exact far_step (c := 421) (N := 2855221) (by decide) hfar hwp
          (by norm_num [completeWeight, b421, ratio, hb])
      · rcases hs with rfl | hfar
        · norm_num [completeWeight, b421, hb]
        · exact far_step (c := 421) (N := 2855221) (by decide) hfar hwp
            (by cases missing <;> norm_num [completeWeight, b421, b862207, b1724413, ratio] <;> simp <;> norm_num)
    by_cases h3391 : c = 3391
    · subst c
      rcases supplier_3391_cases_with_13567_16381_and_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P h16381P hp hd with rfl | rfl | hfar
      · norm_num [completeWeight, b3391Large]
      · exact ((by decide : ¬ 3391 ≤ (421 : ℕ))
          (hmin 421 (by norm_num) (by decide) (by decide) (by decide))).elim
      · exact far_step (c := 3391) (N := 19050637) (by decide) hfar hwp
          (by norm_num [completeWeight, b3391Large, b1736191, ratio])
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
      have hfar := supplier_430783_ge_5088839578_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 430783) (N := 5088839578) (by decide) hfar hwp
        (by norm_num [completeWeight, b430783, ratio])
    by_cases h862207 : c = 862207
    · subst c
      have hs := supplier_862207_cases_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      by_cases hb : missing = .missing1724413
      · have hfar := hs.resolve_left (fun h => hn1724413 hb (h ▸ hp))
        exact far_step (c := 862207) (N := 219000577) (by decide) hfar hwp
          (by norm_num [completeWeight, b862207, ratio, hb])
      · by_cases hb167 : missing = .missing16777183
        · rcases hs with rfl | hfar
          · norm_num [completeWeight, b862207, hb, hb167] <;> simp
          · exact far_step (c := 862207) (N := 219000577) (by decide) hfar hwp
              (by norm_num [completeWeight, b862207, b1724413, ratio, hb, hb167] <;> simp <;> norm_num)
        · exact (hne (by norm_num [completeWeight, b862207, hb, hb167] <;> simp)).elim
    by_cases h1048573 : c = 1048573
    · subst c
      have hfar := supplier_1048573_ge_2147477503_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1048573) (N := 2147477503) (by decide) hfar hwp
        (by norm_num [completeWeight, b1048573, ratio])
    by_cases h1724413 : c = 1724413
    · subst c
      have hfar := supplier_1724413_ge_1462302223_complete_8191 hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1724413) (N := 1462302223) (by decide) hfar hwp
        (by norm_num [completeWeight, b1724413, ratio])
    by_cases h1736191 : c = 1736191
    · subst c
      have hfar := supplier_1736191_ge_222232447_with_three hP hzP E hm4 hm he3 h3div
        h127P h421P h3391P h8191P h13567P hc hp hd
      exact far_step (c := 1736191) (N := 222232447) (by decide) hfar hwp
        (by norm_num [completeWeight, b1736191, ratio])
    by_cases h524287 : c = 524287
    · subst c
      have hs := supplier_524287_cutoff hP E hm4 hp hd
      by_cases hb : missing = .missing862207
      · rcases hs with rfl | hfar
        · norm_num [completeWeight, b524, hb]
        · exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
            (by norm_num [completeWeight, b524, b1048573, ratio, hb])
      · by_cases hb167 : missing = .missing16777183
        · have hg := supplier_524287_two_small_sources_complete_8191 hP hzP E hm4 hm he3 h3div
            h127P h421P h3391P h8191P h13567P hc hp hd
          have hfar := (hg.resolve_left (fun h => hn1048573 hb (h ▸ hp))).resolve_left
            (fun h => hn16777183 hb167 (h ▸ hp))
          exact far_step (c := 524287) (N := 1778381503) (by decide) hfar hwp
            (by norm_num [completeWeight, b524, ratio, hb, hb167] <;> simp)
        · have hfar := hs.resolve_left (fun h => hn1048573 hb (h ▸ hp))
          exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
            (by norm_num [completeWeight, b524, ratio, hb, hb167] <;> simp)
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h131071 : c ≠ 131071 := fun h => hn131071 (h ▸ hc)
    exact (hne (by simp [completeWeight, h3, h5, h7, h13, h31, h127, h211, h421, h3391,
      h8191, h13567, h16381, h430783, h862207, h1048573, h1724413, h1736191, h131071, h524287])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (completeWeight missing) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ completeWeight missing x ∧ completeWeight missing x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, completeWeight missing p) * (536870912 / 536870911)
  let D := (∏ p ∈ refinedLeafExceptions, completeWeight missing p) * refinedLeafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), completeWeight missing x ≤ C := by
    apply mersenne_product_sharp (completeWeight missing)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact complete_mersenne_weights missing
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), completeWeight missing x ≤ D := by
    apply refined_leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · exact complete_leaf_weights missing
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (complete_mersenne_weights missing p hp))
    (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (complete_leaf_weights missing p hp))
    (by norm_num [refinedLeafTail])
  have hX : ∏ x ∈ L, completeWeight missing x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hMin : minimumExponent missing ≤ e := by
    by_cases hs : missing = .missing16777183
    · simpa [minimumExponent, hs] using he5 hs
    · simpa [minimumExponent, hs] using he
  apply table_close hm30 ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) hMin)
    hC0 hD0 (le_refl D) ((complete_products_lt_two missing))
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The complete 8191 core containing 13567, 16381, and 524287
requires 862207 in the case where 3 divides the half valuation. -/
theorem mem_862207_of_complete_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P) : 862207 ∈ P := by
  classical
  by_contra h
  exact complete524287_balance_impossible hP hzP E hm4 hm he h3div h127P h421P h3391P
    h8191P h13567P h16381P h524287P .missing862207 (fun hf => (hf rfl).elim)
    (fun hf => nomatch hf) (fun _ => h) (fun hf => nomatch hf)
    (fun hf => nomatch hf) (fun hf => nomatch hf)

/-- If the simple source 1048573 of 524287 is absent, the source
1724413 of 862207 is required in the complete 8191 core. -/
theorem mem_1724413_of_complete_524287_without_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (hn1048573 : 1048573 ∉ P) : 1724413 ∈ P := by
  classical
  by_contra h
  exact complete524287_balance_impossible hP hzP E hm4 hm he h3div h127P h421P h3391P
    h8191P h13567P h16381P h524287P .missing1724413 (fun _ => hn1048573)
    (fun hf => nomatch hf) (fun hf => nomatch hf) (fun _ => h)
    (fun hf => nomatch hf) (fun hf => nomatch hf)

/-- When Mersenne prime 524287 has no source 1048573 in P, the balance
forces the small sources of 127 and 421 simultaneously. -/
theorem mem_430783_and_862207_of_524287_without_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (hn1048573 : 1048573 ∉ P) : 430783 ∈ P ∧ 862207 ∈ P := by
  classical
  refine ⟨?_, mem_862207_of_complete_524287 hP hzP E hm4 hm he h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P⟩
  by_contra h
  exact complete524287_balance_impossible hP hzP E hm4 hm he h3div h127P h421P h3391P
    h8191P h13567P h16381P h524287P .missing430783 (fun _ => hn1048573)
    (fun _ => h) (fun hf => nomatch hf) (fun hf => nomatch hf)
    (fun hf => nomatch hf) (fun hf => nomatch hf)

/-- When 1048573 is absent and e is at least five, the other
small source 16777183 of 524287 is forced in the complete 8191 core. -/
theorem mem_16777183_of_complete_524287_without_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (hn1048573 : 1048573 ∉ P) (he5 : 5 ≤ e) : 16777183 ∈ P := by
  classical
  by_contra h
  exact complete524287_balance_impossible hP hzP E hm4 hm he h3div h127P h421P h3391P
    h8191P h13567P h16381P h524287P .missing16777183 (fun _ => hn1048573)
    (fun hf => nomatch hf) (fun hf => nomatch hf) (fun hf => nomatch hf) (fun _ => h)
    (fun _ => he5)

/-- The complete 524287 alternative always contains one of the two
small suppliers 430783 and 862207. -/
theorem mem_430783_or_862207_of_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P) : 430783 ∈ P ∨ 862207 ∈ P :=
  Or.inr (mem_862207_of_complete_524287 hP hzP E hm4 hm he h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P)

/-- The additional small divisors raise the cutoff for primes outside
the expanded core of the 524287 alternative. -/
theorem additional_prime_cutoff_complete_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P) :
    ∀ p ∈ P, p ∉ insert 1048573 (insert 430783 (insert 862207
      (insert 524287 (insert 13567 (insert 16381 core8191))))) →
      (if 1048573 ∈ P then 213487 else 301528) ≤ p := by
  classical
  have hC := core_subset hP hzP E hm4 hm (by omega) h127P h421P h3391P h8191P
  let C := insert 524287 (insert 13567 (insert 16381 core8191))
  have hD : C ⊆ P :=
    Finset.insert_subset h524287P (Finset.insert_subset h13567P (Finset.insert_subset h16381P hC))
  intro p hp hn
  by_cases h1048573P : 1048573 ∈ P
  · rw [if_pos h1048573P]
    have h862207 := mem_862207_of_complete_524287 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P
    have hF := Finset.insert_subset h1048573P (Finset.insert_subset h862207 hD)
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 213486) hP (by norm_num) E hF
      (by norm_num [C, core8191, Finset.prod_insert]) p hp
      (fun h => hn (by simp [C] at h ⊢; tauto)))
  · rw [if_neg h1048573P]
    obtain ⟨h430783, h862207⟩ := mem_430783_and_862207_of_524287_without_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
    have hF := Finset.insert_subset h430783 (Finset.insert_subset h862207 hD)
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 301527) hP (by norm_num) E hF
      (by norm_num [C, core8191, Finset.prod_insert]) p hp
      (fun h => hn (by simp [C] at h ⊢; tauto)))

/-- With 430783 present, choose the cutoff for further simple primes
according to whether 1048573 or 1724413 enlarges the core. -/
theorem additional_prime_cutoff_complete_524287_with_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e) (h3div : 3 ∣ m / 2)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h13567P : 13567 ∈ P) (h16381P : 16381 ∈ P) (h524287P : 524287 ∈ P)
    (h430783P : 430783 ∈ P) :
    ∀ p ∈ P, p ∉ insert 1048573 (insert 1724413 (insert 430783 (insert 862207
      (insert 524287 (insert 13567 (insert 16381 core8191)))))) →
      (if 1048573 ∈ P then 423233 else 365426) ≤ p := by
  have hC := core_subset hP hzP E hm4 hm (by omega) h127P h421P h3391P h8191P
  have h862207 := mem_862207_of_complete_524287 hP hzP E hm4 hm he h3div
    h127P h421P h3391P h8191P h13567P h16381P h524287P
  let C := insert 430783 (insert 862207 (insert 524287 (insert 13567 (insert 16381 core8191))))
  have hD : C ⊆ P := Finset.insert_subset h430783P (Finset.insert_subset h862207
    (Finset.insert_subset h524287P (Finset.insert_subset h13567P (Finset.insert_subset h16381P hC))))
  intro p hp hn
  by_cases h1048573P : 1048573 ∈ P
  · rw [if_pos h1048573P]
    have hF := Finset.insert_subset h1048573P hD
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 423232) hP (by norm_num) E hF
      (by norm_num [C, core8191, Finset.prod_insert]) p hp
      (fun h => hn (by simp [C] at h ⊢; tauto)))
  · rw [if_neg h1048573P]
    have h1724413 := mem_1724413_of_complete_524287_without_1048573 hP hzP E hm4 hm he h3div
      h127P h421P h3391P h8191P h13567P h16381P h524287P h1048573P
    have hF := Finset.insert_subset h1724413 hD
    exact Nat.succ_le_of_lt (lower_prod_cutoff (cutoff := 365425) hP (by norm_num) E hF
      (by norm_num [C, core8191, Finset.prod_insert]) p hp
      (fun h => hn (by simp [C] at h ⊢; tauto)))

/-- In the complete 8191 core with 16381 and 524287, 862207 divides n.
If 1048573 is absent, 430783 and 1724413 both divide n. -/
theorem large_h2_8191_524287_supplier_reduction {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h3div : 3 ∣ padicValNat 2 n / 2)
    (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) (hd13567 : 13567 ∣ n) (hd16381 : 16381 ∣ n)
    (hd524287 : 524287 ∣ n) :
    862207 ∣ n ∧ (1048573 ∣ n ∨ (430783 ∣ n ∧ 1724413 ∣ n)) := by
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
  have h524287 := mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287
  have he4 := (by decide : 4 ≤ 32).trans he32
  have hm22 := Nat.succ_le_of_lt ha
  have h862207 := mem_862207_of_complete_524287 hP hzP E h4 hm22 he4 h3div
    h127 h421 h3391 h8191 h13567 h16381 h524287
  refine ⟨dvd_of_mem_prime_filter h862207, ?_⟩
  by_cases hd104 : 1048573 ∣ n
  · exact Or.inl hd104
  · have hn1048573 : 1048573 ∉ P := fun hp => hd104 (dvd_of_mem_prime_filter hp)
    have h430783 := (mem_430783_and_862207_of_524287_without_1048573 hP hzP E h4
      hm22 he4 h3div h127 h421 h3391 h8191 h13567 h16381 h524287 hn1048573).1
    have h1724413 := mem_1724413_of_complete_524287_without_1048573 hP hzP E h4
      hm22 he4 h3div h127 h421 h3391 h8191 h13567 h16381 h524287 hn1048573
    exact Or.inr ⟨dvd_of_mem_prime_filter h430783, dvd_of_mem_prime_filter h1724413⟩

/-- In the complete 8191 core with 16381 and 524287, at least two of
1048573, 430783, and 862207 divide the original integer. -/
theorem large_h2_8191_524287_small_suppliers {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h3div : 3 ∣ padicValNat 2 n / 2)
    (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) (hd13567 : 13567 ∣ n) (hd16381 : 16381 ∣ n)
    (hd524287 : 524287 ∣ n) :
    (1048573 ∣ n ∧ (430783 ∣ n ∨ 862207 ∣ n)) ∨ (430783 ∣ n ∧ 862207 ∣ n) := by
  obtain ⟨h862207, h1048573 | ⟨h430783, _⟩⟩ :=
    large_h2_8191_524287_supplier_reduction h hS he h4 ha h3div hd3391 hd8191 hd13567 hd16381 hd524287
  · exact Or.inl ⟨h1048573, Or.inr h862207⟩
  · exact Or.inr ⟨h430783, h862207⟩

end OMA.Erdos1052Z53With421.Branch8191
