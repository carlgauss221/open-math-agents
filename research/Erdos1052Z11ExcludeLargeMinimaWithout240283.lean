import Erdos1052Z11SmallWithout240283
import Erdos1052Z11Assigned1783And1933
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ExcludeLargeMinimaWithout240283

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11Assigned1783And1933 (assigned_source1783_ge assigned_source1933_ge)
open OMA.Erdos1052Z11Branch223Sieve (branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11FineLeavesFirstLayer (fineRemainder)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private def candidate : Fin 3 → ℕ := ![153337, 166237, 228223]

private def weight43 (i : Fin 3) : ℚ :=
  W 43 * if i = 2 then B (candidate i + 1) else B (candidate i)

private def weight1783 (i : Fin 3) : ℚ :=
  W 1783 * if i = 0 then 1 else if i = 1 then B 228223 else B (candidate i)

private def weight1933 (i : Fin 3) : ℚ :=
  W 1933 * if i = 1 then 1 else B 7472977

private def weight (i : Fin 3) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783 i)
  else if p = 223 then W 223 * weight1783 i
  else if p = 1783 then weight1783 i
  else if p = 43 then weight43 i
  else if p = 127 then W 127 * B 452881
  else if p = 241 then W 241 * B (candidate i + 1)
  else if p = 967 then W 967 * weight1933 i
  else if p = 1933 then weight1933 i
  else B p

private theorem weight_bounds (i : Fin 3) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight i p ∧ weight i p ≤ B p := by
  by_cases hc3 : p = 3
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc5 : p = 5
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc31 : p = 31
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc61 : p = 61
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc7 : p = 7
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc223 : p = 223
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc1783 : p = 1783
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc43 : p = 43
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc127 : p = 127
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc241 : p = 241
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc967 : p = 967
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc1933 : p = 1933
  · subst p
    fin_cases i <;> decide +kernel
  have hw : weight i p = B p := by
    simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {i : Fin 3} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight i c) : W c * weight i p ≤ weight i c := by
  have hp' := (weight_bounds i (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def omitted : Finset ℕ := {8191, 131071, 5323, 117127}

private def leafWeight (i : Fin 3) (p : ℕ) : ℚ :=
  if p ∈ omitted then 1 else weight i p

private theorem leafWeight_one (i : Fin 3) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight i p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds i hp).1

private def leafCap (i : Fin 3) : ℚ :=
  let β := leafWeight i
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) *
  ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)

private theorem seed_cap_lt_two (i : Fin 3) :
    (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) * leafCap i < 2 := by
  fin_cases i <;> decide +kernel

private theorem exclude_case (i : Fin 3) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P)
    (hCand : candidate i ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → candidate i ≤ p) : False := by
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
  have hNotCoreSource : ∀ c ∈ ({43, 241} : Finset ℕ), ∀ p ∈ core,
      ¬ c ∣ p + 1 := by decide
  have source_above_candidate (c p : ℕ) (hp : p ∈ P) (hd : c ∣ p + 1)
      (hset : c ∈ ({43, 241} : Finset ℕ)) (hn : ¬ c ∣ candidate i + 1) :
      candidate i + 1 ≤ p := by
    have hBound := hMin p hp (fun hpCore => hNotCoreSource c hset p hpCore hd)
    have hNe : p ≠ candidate i := fun eq => hn (eq ▸ hd)
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight i c ≠ B c → W c * weight i p ≤ weight i c := by
    intro p hp c _ hd hmin hne
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      fin_cases i <;> decide +kernel
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
      subst p
      fin_cases i <;> decide +kernel
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      fin_cases i <;> decide +kernel
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 h1783 hd (by decide)
      subst p
      fin_cases i <;> decide +kernel
    by_cases hc1783 : c = 1783
    · subst c
      fin_cases i
      · have eq := F3 1783 (by decide) (by decide) (by decide) p hp 153337 hCand hd (by decide)
        subst p
        exact (by decide : ¬ 1783 ≤ 43).elim (hmin 43 (by decide) (by decide) (by decide) (by decide))
      · exact far (by decide)
          (assigned_source1783_ge (hP p hp).1 (hP p hp).2 hd hmin) (by decide +kernel)
      · have eq := F3 1783 (by decide) (by decide) (by decide) p hp 228223 hCand hd (by decide)
        subst p
        decide +kernel
    by_cases hc43 : c = 43
    · subst c
      fin_cases i
      · have eq := F3 43 (by decide) (by decide) (by decide) p hp 153337 hCand hd (by decide)
        subst p
        decide +kernel
      · have eq := F3 43 (by decide) (by decide) (by decide) p hp 166237 hCand hd (by decide)
        subst p
        decide +kernel
      · exact far (by decide) (source_above_candidate 43 p hp hd (by decide) (by decide))
          (by decide +kernel)
    by_cases hc127 : c = 127
    · subst c
      have hs := (branch223_cutoffs_of_balance hP hm4 he4 h223 E).2 p hp hd
      have hlo := hs.resolve_left (fun eq => h240283 (eq ▸ hp))
      exact far (by decide) hlo (by fin_cases i <;> decide +kernel)
    by_cases hc241 : c = 241
    · subst c
      have hlo := source_above_candidate 241 p hp hd (by decide) (by fin_cases i <;> decide)
      exact far (by fin_cases i <;> decide) hlo (by fin_cases i <;> decide +kernel)
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      fin_cases i <;> decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      fin_cases i
      · exact far (by decide) (assigned_source1933_ge (hP p hp).1 (hP p hp).2 hd hmin)
          (by decide +kernel)
      · have eq := F3 1933 (by decide) (by decide) (by decide) p hp 166237 hCand hd (by decide)
        subst p
        exact (by decide : ¬ 1933 ≤ 43).elim (hmin 43 (by decide) (by decide) (by decide) (by decide))
      · exact far (by decide) (assigned_source1933_ge (hP p hp).1 (hP p hp).2 hd hmin)
          (by decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43,
      hc127, hc241, hc967, hc1933, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight i)
      (fun p hp => weight_bounds i (hP p hp).1.two_le) hstep
  have hOmitted : ∀ p ∈ omitted, p < 153337 ∧ p ∉ core := by decide
  have hCandLarge : 153337 ≤ candidate i := by fin_cases i <;> decide
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight i p = weight i p := by
    have hnot : p ∉ omitted := by
      intro hmem
      obtain ⟨hsmall, hout⟩ := hOmitted p hmem
      exact (not_le_of_gt hsmall) (hCandLarge.trans (hMin p (hLP hp) hout))
    simp only [leafWeight, if_neg hnot]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight i p ∧ leafWeight i p ≤ B p :=
    ⟨leafWeight_one i (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (weight_bounds i (hLp p hp).1.two_le).2⟩
  have hM := mersenne_product_with524287 (leafWeight i) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one i (p := p) hp)
  have hZ := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product (leafWeight i) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one i (by decide)) (leafWeight_one i (by decide))
    (leafWeight_one i (by decide)) (leafWeight_one i (by decide))
    (leafWeight_one i (by decide)) (leafWeight_one i (by decide))
  have hsplit : ∏ p ∈ L, leafWeight i p = (∏ p ∈ M, leafWeight i p) * ∏ p ∈ Z, leafWeight i p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight i)
  have hconvert : ∏ p ∈ L, weight i p = ∏ p ∈ L, leafWeight i p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight i p ≤ leafCap i := by
    rw [hconvert, hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (by fin_cases i <;> decide +kernel)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 22 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds i (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two i)

/-- None of 153337, 166237, and 228223 can be the least simple prime
outside the core when 1783 is present and 240283 is absent. -/
theorem impossible_of_minimum {m e d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P) (hd : d ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → d ≤ p)
    (hCases : d = 153337 ∨ d = 166237 ∨ d = 228223) : False := by
  rcases hCases with rfl | rfl | rfl
  · exact exclude_case 0 hP E hm he hm4 he4 hC h240283 hd hMin
  · exact exclude_case 1 hP E hm he hm4 he4 hC h240283 hd hMin
  · exact exclude_case 2 hP E hm he hm4 he4 hC h240283 hd hMin

end OMA.Erdos1052Z11ExcludeLargeMinimaWithout240283
