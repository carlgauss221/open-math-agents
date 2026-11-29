import Erdos1052Z11After676147At493567Third
import Erdos1052Z11Source2704591At493567Third
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11After1048573At493567Third

open scoped BigOperators
open OMA.Erdos1052Z11After493567Third (incompatible_676147_and_1048573_of_balance)
open OMA.Erdos1052Z11SourceCutsAt30271Minimum
  (assigned_source30271_cases assigned_source1331923_ge)
open OMA.Erdos1052Z11Source2704591At493567Third
  (assigned_source127_cases assigned_source2704591_cases assigned_source5409181_cases
    assigned_source10818361_ge)
open OMA.Erdos1052Z11RefinedSourcesAt493567Third (assigned_source1933_ge assigned_source493567_ge)
open OMA.Erdos1052Z11AssignedSourcesAt240283 (assigned_source_228223)
open OMA.Erdos1052Z11Required4194271At240283 (assigned_source_1048573)
open OMA.Erdos1052Z11FineLeavesWithout7496191 (tailBound)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287
open private outside_lower_bound from Erdos1052Z11RefinedSourcesAt493567Third
open private leaf_product assigned_large_source_ge from Erdos1052Z11CloseWithout228223At240283
open private lower_bound_of_extension from Erdos1052Z11After676147At493567Third

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

/-- The 16-prime core at 493567 with 1048573 adjoined. -/
def core : Finset ℕ := insert 1048573 OMA.Erdos1052Z11After493567Third.core

/-- The core after the newly required divisor 1331923. -/
def extendedCore : Finset ℕ := insert 1331923 core

private def weight10818361 : ℚ := W 10818361 * B 346187551
private def weight5409181 : ℚ := W 5409181 * weight10818361
private def weight2704591 : ℚ := W 2704591 * weight5409181

private def weight1331923 : ℚ := W 1331923 * B 681944575
private def weight30271 (tight : Bool) : ℚ :=
  W 30271 * if tight then weight1331923 else B 15498751

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight1783 : ℚ := W 1783 * weight228223
private def weight493567 : ℚ := W 493567 * B 252706303
private def weight1048573 : ℚ := W 1048573 * B 46137211

private def weight (tight : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783)
  else if p = 223 then W 223 * weight1783
  else if p = 1783 then weight1783
  else if p = 43 then W 43 * weight30271 tight
  else if p = 127 then W 127 * B (if tight then 8800000 else 3047999)
  else if p = 241 then W 241 * weight493567
  else if p = 967 then W 967 * (W 1933 * B 29938303)
  else if p = 1933 then W 1933 * B 29938303
  else if p = 30271 then weight30271 tight
  else if p = 1331923 then weight1331923
  else if p = 228223 then weight228223
  else if p = 493567 then weight493567
  else if p = 524287 then W 524287 * weight1048573
  else if p = 1048573 then weight1048573
  else if p = 2704591 then weight2704591
  else if p = 5409181 then weight5409181
  else if p = 10818361 then weight10818361
  else if p = 7496191 then W 7496191 * B 329832403
  else if p = 10307263 then W 10307263 * B 453519571
  else B p

private theorem weight_bounds (tight : Bool) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight tight p ∧ weight tight p ≤ B p := by
  by_cases hc3 : p = 3
  · subst p
    cases tight <;> decide +kernel
  by_cases hc5 : p = 5
  · subst p
    cases tight <;> decide +kernel
  by_cases hc31 : p = 31
  · subst p
    cases tight <;> decide +kernel
  by_cases hc61 : p = 61
  · subst p
    cases tight <;> decide +kernel
  by_cases hc7 : p = 7
  · subst p
    cases tight <;> decide +kernel
  by_cases hc223 : p = 223
  · subst p
    cases tight <;> decide +kernel
  by_cases hc1783 : p = 1783
  · subst p
    cases tight <;> decide +kernel
  by_cases hc43 : p = 43
  · subst p
    cases tight <;> decide +kernel
  by_cases hc127 : p = 127
  · subst p
    cases tight <;> decide +kernel
  by_cases hc241 : p = 241
  · subst p
    cases tight <;> decide +kernel
  by_cases hc967 : p = 967
  · subst p
    cases tight <;> decide +kernel
  by_cases hc1933 : p = 1933
  · subst p
    cases tight <;> decide +kernel
  by_cases hc30271 : p = 30271
  · subst p
    cases tight <;> decide +kernel
  by_cases hc1331923 : p = 1331923
  · subst p
    cases tight <;> decide +kernel
  by_cases hc228223 : p = 228223
  · subst p
    cases tight <;> decide +kernel
  by_cases hc493567 : p = 493567
  · subst p
    cases tight <;> decide +kernel
  by_cases hc524287 : p = 524287
  · subst p
    cases tight <;> decide +kernel
  by_cases hc1048573 : p = 1048573
  · subst p
    cases tight <;> decide +kernel
  by_cases hc2704591 : p = 2704591
  · subst p
    cases tight <;> decide +kernel
  by_cases hc5409181 : p = 5409181
  · subst p
    cases tight <;> decide +kernel
  by_cases hc10818361 : p = 10818361
  · subst p
    cases tight <;> decide +kernel
  by_cases hc7496191 : p = 7496191
  · subst p
    cases tight <;> decide +kernel
  by_cases hc10307263 : p = 10307263
  · subst p
    cases tight <;> decide +kernel
  have hw : weight tight p = B p := by
    simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc1331923, hc228223, hc493567, hc524287, hc1048573, hc2704591,
      hc5409181, hc10818361, hc7496191, hc10307263, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {tight : Bool} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight tight c) : W c * weight tight p ≤ weight tight c := by
  have hp' := (weight_bounds tight (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def smallOmitted : Finset ℕ := {8191, 5323, 117127, 131071}

private def omitted (tight : Bool) : Finset ℕ :=
  if tight then insert 7496191 smallOmitted else smallOmitted

private def leafWeight (tight : Bool) (p : ℕ) : ℚ :=
  if p ∈ omitted tight then 1 else weight tight p

private theorem leafWeight_one (tight : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight tight p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds tight hp).1

private def leafCap (tight : Bool) : ℚ :=
  let β := leafWeight tight
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) *
  (((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * tailBound) * β 7496191)

private theorem seed_cap_lt_two (tight : Bool) :
    (1 + 1 / (2 : ℚ) ^ 78) * (1 + 1 / (11 : ℚ) ^ 10) * leafCap tight < 2 := by
  cases tight <;> decide +kernel

private theorem exclude_case (tight : Bool) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : core ⊆ P)
    (hNo1331923 : tight = false → 1331923 ∉ P)
    (hExtra : tight = true → ∀ p ∈ P, p ∉ extendedCore → 8800000 ≤ p)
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
  have h1048573 : 1048573 ∈ P := hC (by decide)
  have hCore16 : OMA.Erdos1052Z11After493567Third.core ⊆ P := fun q hq =>
    hC (Finset.mem_insert_of_mem hq)
  have hNo676147 : 676147 ∉ P := fun hp =>
    incompatible_676147_and_1048573_of_balance hP E hCore16 hp h1048573
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hTwo : 2 ^ 78 ∣ ∏ q ∈ core, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 6 ∣ ∏ q ∈ core, (q + 1) := by decide +kernel
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hC
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have he10 : 10 ≤ e := by
    by_contra! hlt
    have he6 : e = 6 := by omega
    obtain ⟨_, _, _, _, _, _, F7, _⟩ := facts hP hK E
    have hd : 13 ∣ 1 + 11 ^ e := he6.symm ▸ (by decide : 13 ∣ 1 + 11 ^ 6)
    exact h13 (F7 13 (by decide) (by decide) (by decide) hd)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight tight c ≠ B c → W c * weight tight p ≤ weight tight c := by
    intro p hp c _ hd hmin hne
    have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      cases tight <;> decide +kernel
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
      subst p
      cases tight <;> decide +kernel
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      cases tight <;> decide +kernel
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 h1783 hd (by decide)
      subst p
      cases tight <;> decide +kernel
    by_cases hc1783 : c = 1783
    · subst c
      have eq := F3 1783 (by decide) (by decide) (by decide) p hp 228223 h228223 hd (by decide)
      rw [eq]
      cases tight <;> decide +kernel
    by_cases hc43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 30271 h30271 hd (by decide)
      rw [eq]
      cases tight <;> decide +kernel
    by_cases hc127 : c = 127
    · subst c
      cases tight with
      | false =>
        rcases assigned_source127_cases hP E hCore16 hThird hp hd hmin with rfl | rfl | hlo
        · exact (hNo676147 hp).elim
        · decide +kernel
        · exact far (by decide) hlo (by decide +kernel)
      | true =>
        have hNoCore : ∀ q ∈ extendedCore, ¬ 127 ∣ q + 1 := by decide
        have hlo := hExtra rfl p hp (fun hOn => hNoCore p hOn hd)
        exact far (by decide) hlo (by decide +kernel)
    by_cases hc241 : c = 241
    · subst c
      have eq := F3 241 (by decide) (by decide) (by decide) p hp 493567 h493567 hd (by decide)
      rw [eq]
      cases tight <;> decide +kernel
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      rw [eq]
      cases tight <;> decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      exact far (by decide) (assigned_source1933_ge hP E hThird hp hd hmin)
        (by cases tight <;> decide +kernel)
    by_cases hc30271 : c = 30271
    · subst c
      rcases assigned_source30271_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases tight
        · exact (hNo1331923 rfl hp).elim
        · decide +kernel
      · exact far (by decide) hlo (by cases tight <;> decide +kernel)
    by_cases hc1331923 : c = 1331923
    · subst c
      exact far (by decide) (assigned_source1331923_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases tight <;> decide +kernel)
    by_cases hc2704591 : c = 2704591
    · subst c
      rcases assigned_source2704591_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases tight <;> decide +kernel
      · exact far (by decide) hlo (by cases tight <;> decide +kernel)
    by_cases hc5409181 : c = 5409181
    · subst c
      rcases assigned_source5409181_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases tight <;> decide +kernel
      · exact far (by decide) hlo (by cases tight <;> decide +kernel)
    by_cases hc10818361 : c = 10818361
    · subst c
      exact far (by decide) (assigned_source10818361_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases tight <;> decide +kernel)
    by_cases hc7496191 : c = 7496191
    · subst c
      exact far (by decide) (assigned_large_source_ge (hP p hp).1 (hP p hp).2
        (Or.inl rfl) hd hmin') (by cases tight <;> decide +kernel)
    by_cases hc10307263 : c = 10307263
    · subst c
      exact far (by decide) (assigned_large_source_ge (hP p hp).1 (hP p hp).2
        (Or.inr rfl) hd hmin') (by cases tight <;> decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by cases tight <;> decide +kernel)
    by_cases hc493567 : c = 493567
    · subst c
      exact far (by decide) (assigned_source493567_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases tight <;> decide +kernel)
    by_cases hc524287 : c = 524287
    · subst c
      have h524prime := (hP 524287 (hC (by decide : 524287 ∈ core))).1
      have eq := F3 524287 h524prime (by decide) (by decide) p hp 1048573 h1048573 hd (by decide)
      rw [eq]
      cases tight <;> decide +kernel
    by_cases hc1048573 : c = 1048573
    · subst c
      exact far (by decide) (assigned_source_1048573 (hP p hp).1 (hP p hp).2 hd hmin')
        (by cases tight <;> decide +kernel)
    exact (hne (by
      simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc1331923, hc228223, hc493567, hc524287, hc1048573, hc2704591,
      hc5409181, hc10818361, hc7496191, hc10307263, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight tight)
      (fun p hp => weight_bounds tight (hP p hp).1.two_le) hstep
  have hSmall : ∀ p ∈ smallOmitted, p < 493567 ∧ p ∉ OMA.Erdos1052Z11After493567Third.core :=
    by decide
  have hNoSmall (p : ℕ) (hp : p ∈ P) : p ∉ smallOmitted := by
    intro hmem
    obtain ⟨hlo, hout⟩ := hSmall p hmem
    exact (not_le_of_gt hlo) (outside_lower_bound hThird hp hout)
  have hNotOmitted (p : ℕ) (hp : p ∈ P) : p ∉ omitted tight := by
    cases tight
    · exact hNoSmall p hp
    · intro hmem
      change p ∈ insert 7496191 smallOmitted at hmem
      rcases Finset.mem_insert.mp hmem with rfl | h
      · exact (by decide : ¬ 8800000 ≤ 7496191) (hExtra rfl _ hp (by decide))
      · exact hNoSmall p hp h
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight tight p = weight tight p := by
    simp only [leafWeight, if_neg (hNotOmitted p (hLP hp))]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight tight p ∧ leafWeight tight p ≤ B p :=
    ⟨leafWeight_one tight (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (weight_bounds tight (hLp p hp).1.two_le).2⟩
  have hM := mersenne_product_with524287 (leafWeight tight) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one tight (p := p) hp)
  have hZ := leaf_product (leafWeight tight) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one tight (by decide)) (leafWeight_one tight (by decide))
    (leafWeight_one tight (by decide)) (leafWeight_one tight (by decide))
    (leafWeight_one tight (by decide)) (leafWeight_one tight (by decide))
    (leafWeight_one tight (by decide))
  have hsplit : ∏ p ∈ L, leafWeight tight p = (∏ p ∈ M, leafWeight tight p) * ∏ p ∈ Z, leafWeight tight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight tight)
  have hconvert : ∏ p ∈ L, weight tight p = ∏ p ∈ L, leafWeight tight p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight tight p ≤ leafCap tight := by
    rw [hconvert, hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (by cases tight <;> decide +kernel)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 78 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he10)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 78) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds tight (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two tight)

/-- The subcase with 493567 third and 1048573 present requires 1331923. -/
theorem required_1331923_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (hC : core ⊆ P)
    (hThird : ∀ p ∈ P, p ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      p ≠ 228223 → 493567 ≤ p) : 1331923 ∈ P := by
  by_contra hn
  exact exclude_case false hP E hm4 he4 h13 hC (fun _ => hn) (by intro h; contradiction) hThird

/-- The enlarged core with 1331923 requires a further simple prime below 8800000. -/
theorem further_prime_lt_8800000_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (hC : core ⊆ P)
    (hThird : ∀ p ∈ P, p ∉ OMA.Erdos1052Z11SourceCutsAt30271Minimum.core →
      p ≠ 228223 → 493567 ≤ p) : ∃ p ∈ P, p ∉ extendedCore ∧ p < 8800000 := by
  by_contra hn
  have hlo (p : ℕ) (hp : p ∈ P) (hout : p ∉ extendedCore) : 8800000 ≤ p :=
    le_of_not_gt fun hlt => hn ⟨p, hp, hout, hlt⟩
  exact exclude_case true hP E hm4 he4 h13 hC (by intro h; contradiction) (fun _ => hlo) hThird

/-- Beyond the 18-prime core, every simple prime is at least 1579970. -/
theorem further_ge_1579970_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hC : core ⊆ P) (h1331923 : 1331923 ∈ P)
    (hp : p ∈ P) (hout : p ∉ extendedCore) : 1579970 ≤ p :=
  lower_bound_of_extension hP E (Finset.insert_subset h1331923 hC) (by decide +kernel) hp hout

end OMA.Erdos1052Z11After1048573At493567Third
