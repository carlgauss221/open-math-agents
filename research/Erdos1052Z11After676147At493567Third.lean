import Erdos1052Z11OneSourceAt493567Third
import Erdos1052Z11SourceCutsAt228223Second
import Erdos1052Z11CloseWithout228223At240283
import Erdos1052Z11AssignedSourcesAt240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11After676147At493567Third

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum
  (assigned_source30271_cases)
open OMA.Erdos1052Z11After493567Third (core incompatible_676147_and_1048573_of_balance)
open OMA.Erdos1052Z11RefinedSourcesAt493567Third
  (assigned_source1933_ge assigned_source493567_ge)
open private outside_lower_bound from Erdos1052Z11RefinedSourcesAt493567Third
open OMA.Erdos1052Z11AssignedSourcesAt240283 (assigned_source_228223)
open OMA.Erdos1052Z11Required1048573At240283 (assigned_source_524287)
open OMA.Erdos1052Z11SourceCutsAt228223Second (assigned_source676147_cases)
open OMA.Erdos1052Z11FineLeavesWithout7496191 (tailBound)
open private leaf_product assigned_large_source_ge from Erdos1052Z11CloseWithout228223At240283
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight1783 : ℚ := W 1783 * weight228223
private def weight493567 : ℚ := W 493567 * B 252706303
private def weight30271 : ℚ := W 30271 * B 15498751
private def weight676147 : ℚ := W 676147 * B 29750467

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783)
  else if p = 223 then W 223 * weight1783
  else if p = 1783 then weight1783
  else if p = 43 then W 43 * weight30271
  else if p = 127 then W 127 * weight676147
  else if p = 241 then W 241 * weight493567
  else if p = 967 then W 967 * (W 1933 * B 29938303)
  else if p = 1933 then W 1933 * B 29938303
  else if p = 30271 then weight30271
  else if p = 676147 then weight676147
  else if p = 228223 then weight228223
  else if p = 493567 then weight493567
  else if p = 524287 then W 524287 * B 16777183
  else if p = 7496191 then W 7496191 * B 329832403
  else if p = 10307263 then W 10307263 * B 453519571
  else B p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight p ∧ weight p ≤ B p := by
  by_cases hc3 : p = 3
  · subst p
    decide +kernel
  by_cases hc5 : p = 5
  · subst p
    decide +kernel
  by_cases hc31 : p = 31
  · subst p
    decide +kernel
  by_cases hc61 : p = 61
  · subst p
    decide +kernel
  by_cases hc7 : p = 7
  · subst p
    decide +kernel
  by_cases hc223 : p = 223
  · subst p
    decide +kernel
  by_cases hc1783 : p = 1783
  · subst p
    decide +kernel
  by_cases hc43 : p = 43
  · subst p
    decide +kernel
  by_cases hc127 : p = 127
  · subst p
    decide +kernel
  by_cases hc241 : p = 241
  · subst p
    decide +kernel
  by_cases hc967 : p = 967
  · subst p
    decide +kernel
  by_cases hc1933 : p = 1933
  · subst p
    decide +kernel
  by_cases hc30271 : p = 30271
  · subst p
    decide +kernel
  by_cases hc228223 : p = 228223
  · subst p
    decide +kernel
  by_cases hc493567 : p = 493567
  · subst p
    decide +kernel
  by_cases hc524287 : p = 524287
  · subst p
    decide +kernel
  by_cases hc676147 : p = 676147
  · subst p
    decide +kernel
  by_cases hc7496191 : p = 7496191
  · subst p
    decide +kernel
  by_cases hc10307263 : p = 10307263
  · subst p
    decide +kernel
  have hw : weight p = B p := by
    simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc228223, hc493567, hc524287, hc676147, hc7496191, hc10307263, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight c) : W c * weight p ≤ weight c := by
  have hp' := (weight_bounds (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def omitted : Finset ℕ := {8191, 5323, 117127, 131071}

private def leafWeight (p : ℕ) : ℚ :=
  if p ∈ omitted then 1 else weight p

private theorem leafWeight_one {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds hp).1

private def leafCap : ℚ :=
  let β := leafWeight
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) *
  (((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * tailBound) * β 7496191)

private theorem seed_cap_lt_two :
    (1 + 1 / (2 : ℚ) ^ 78) * (1 + 1 / (11 : ℚ) ^ 10) * leafCap < 2 := by
  decide +kernel

private theorem exclude_case {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 78 ≤ m) (he : 10 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h676147 : 676147 ∈ P) (hNo1048573 : 1048573 ∉ P)
    (hNo1331923 : 1331923 ∉ P) (hNo1352293 : 1352293 ∉ P)
    (hThird : ∀ p ∈ P, p ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      p ≠ 228223 → 493567 ≤ p) : False := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5 : 5 ∈ P := hC (by decide : 5 ∈ core)
  have h61 : 61 ∈ P := hC (by decide : 61 ∈ core)
  have h223 : 223 ∈ P := hC (by decide : 223 ∈ core)
  have h1783 : 1783 ∈ P := hC (by decide : 1783 ∈ core)
  have h1933 : 1933 ∈ P := hC (by decide : 1933 ∈ core)
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h30271 : 30271 ∈ P := hC (by decide : 30271 ∈ core)
  have h228223 : 228223 ∈ P := hC (by decide)
  have h493567 : 493567 ∈ P := hC (by decide)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c _ hd hmin hne
    have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      decide +kernel
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
      subst p
      decide +kernel
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      decide +kernel
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 h1783 hd (by decide)
      subst p
      decide +kernel
    by_cases hc1783 : c = 1783
    · subst c
      have eq := F3 1783 (by decide) (by decide) (by decide) p hp 228223 h228223 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 30271 h30271 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc127 : c = 127
    · subst c
      have eq := F3 127 (by decide) (by decide) (by decide) p hp 676147 h676147 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc241 : c = 241
    · subst c
      have eq := F3 241 (by decide) (by decide) (by decide) p hp 493567 h493567 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      exact far (by decide) (assigned_source1933_ge hP E hThird hp hd hmin)
        (by decide +kernel)
    by_cases hc30271 : c = 30271
    · subst c
      rcases assigned_source30271_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact (hNo1331923 hp).elim
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc676147 : c = 676147
    · subst c
      rcases assigned_source676147_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · exact (hNo1352293 hp).elim
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc7496191 : c = 7496191
    · subst c
      exact far (by decide) (assigned_large_source_ge (hP p hp).1 (hP p hp).2
        (Or.inl rfl) hd hmin') (by decide +kernel)
    by_cases hc10307263 : c = 10307263
    · subst c
      exact far (by decide) (assigned_large_source_ge (hP p hp).1 (hP p hp).2
        (Or.inr rfl) hd hmin') (by decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      exact far (by decide) (assigned_source493567_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc524287 : c = 524287
    · subst c
      rcases assigned_source_524287 (hP p hp).1 (hP p hp).2 hd hmin' with rfl | hlo
      · exact (hNo1048573 hp).elim
      · exact far (by decide) hlo (by decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc228223, hc493567, hc524287, hc676147, hc7496191, hc10307263, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight)
      (fun p hp => weight_bounds (hP p hp).1.two_le) hstep
  have hOmitted : ∀ p ∈ omitted, p < 493567 ∧ p ∉ core := by decide
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight p = weight p := by
    have hnot : p ∉ omitted := by
      intro hmem
      obtain ⟨hlow, hout⟩ := hOmitted p hmem
      exact (not_le_of_gt hlow) (outside_lower_bound hThird (hLP hp) hout)
    simp only [leafWeight, if_neg hnot]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight p ∧ leafWeight p ≤ B p :=
    ⟨leafWeight_one (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (weight_bounds (hLp p hp).1.two_le).2⟩
  have hM := mersenne_product_with524287 (leafWeight) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one (p := p) hp)
  have hZ := leaf_product (leafWeight) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide))
  have hsplit : ∏ p ∈ L, leafWeight p = (∏ p ∈ M, leafWeight p) * ∏ p ∈ Z, leafWeight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight)
  have hconvert : ∏ p ∈ L, weight p = ∏ p ∈ L, leafWeight p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight p ≤ leafCap := by
    rw [hconvert, hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (by decide +kernel)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 78 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 78) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two)

/-- In the 676147-present part of the 493567-third subcase, exactly one
of 1331923 and 1352293 is a simple prime divisor. -/
theorem exactly_one_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (hC : core ⊆ P) (h676147 : 676147 ∈ P)
    (hThird : ∀ q ∈ P, q ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      q ≠ 228223 → 493567 ≤ q) :
    (1331923 ∈ P ∧ 1352293 ∉ P) ∨ (1331923 ∉ P ∧ 1352293 ∈ P) := by
  by_cases h1331923 : 1331923 ∈ P
  · left
    refine ⟨h1331923, ?_⟩
    intro h1352293
    exact lower_kill hP (by decide : Nat.Prime 11) E
      (Finset.insert_subset h1352293 (Finset.insert_subset h1331923
        (Finset.insert_subset h676147 hC))) (by decide +kernel)
  right
  refine ⟨h1331923, ?_⟩
  by_contra h1352293
  have hNo1048573 : 1048573 ∉ P := fun h104 =>
    incompatible_676147_and_1048573_of_balance hP E hC h676147 h104
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hTwo : 2 ^ 77 ∣ ∏ q ∈ core, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 6 ∣ ∏ q ∈ core, (q + 1) := by decide +kernel
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hC
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hm78 : 78 ≤ m := by omega
  have he10 : 10 ≤ e := by
    by_contra! ht
    have he6 : e = 6 := by omega
    obtain ⟨_, _, _, _, _, _, F7, _⟩ := facts hP hK E
    have hd : 13 ∣ 1 + 11 ^ e := he6.symm ▸ (by decide : 13 ∣ 1 + 11 ^ 6)
    exact h13 (F7 13 (by decide) (by decide) (by decide) hd)
  exact exclude_case hP E hm78 he10 hm4 he4 hC h676147 hNo1048573 h1331923 h1352293 hThird

private theorem lower_bound_of_extension {m e N p : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : S ⊆ P) (hCap : (2 : ℚ) ≤ W (N - 1) * ∏ q ∈ S, W q)
    (hp : p ∈ P) (hOut : p ∉ S) : N ≤ p := by
  by_contra! hSmall
  have hpPos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hP p hp).1.pos
  have hpLe : (p : ℚ) ≤ ((N - 1 : ℕ) : ℚ) := by exact_mod_cast (show p ≤ N - 1 by omega)
  have hW : W (N - 1) ≤ W p := by
    unfold W
    exact add_le_add_right (one_div_le_one_div_of_le hpPos hpLe) 1
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hC)
  rw [Finset.prod_insert hOut]
  exact hCap.trans (mul_le_mul_of_nonneg_right hW
    (Finset.prod_nonneg fun q _ => zero_le_one.trans (weight_one q)))

/-- With 676147 and 1331923 present, all remaining simple primes
are at least 9290851. -/
theorem further_ge_9290851_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : core ⊆ P) (h676147 : 676147 ∈ P) (h1331923 : 1331923 ∈ P)
    (hp : p ∈ P) (hOut : p ∉ insert 1331923 (insert 676147 core)) : 9290851 ≤ p :=
  lower_bound_of_extension hP E
    (Finset.insert_subset h1331923 (Finset.insert_subset h676147 hC)) (by decide +kernel) hp hOut

/-- With 676147 and 1352293 present, all remaining simple primes
are at least 8407445. -/
theorem further_ge_8407445_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : core ⊆ P) (h676147 : 676147 ∈ P) (h1352293 : 1352293 ∈ P)
    (hp : p ∈ P) (hOut : p ∉ insert 1352293 (insert 676147 core)) : 8407445 ≤ p :=
  lower_bound_of_extension hP E
    (Finset.insert_subset h1352293 (Finset.insert_subset h676147 hC)) (by decide +kernel) hp hOut

end OMA.Erdos1052Z11After676147At493567Third
