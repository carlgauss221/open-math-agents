import Erdos1052Z11ThreeMinimaWithout240283
import Erdos1052Z11SourceCutsAt117127Minimum
import Erdos1052Z11Source241WithLargeMinimum
import Erdos1052Z11AssignedSourcesAt240283
import Erdos1052Z11RequiredExponents
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Exclude117127Minimum

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11Source241WithLargeMinimum (assigned_source241_ge)
open OMA.Erdos1052Z11SourceCutsAt82903 (assigned_source1783_cases assigned_source127_ge)
open OMA.Erdos1052Z11SourceCutsAt117127Minimum
  (assigned_source43_cases assigned_source166237_cases assigned_source332473_ge)
open OMA.Erdos1052Z11Assigned1783And1933 (assigned_source1933_ge)
open OMA.Erdos1052Z11AssignedSourcesAt240283 (assigned_source_228223)
open OMA.Erdos1052Z11At166237Bounds (three_assigned_source_bounds)
open OMA.Erdos1052Z11Branch223Sieve (branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11FineLeavesFirstLayer (fineRemainder)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287
open private assigned131071_ge from Erdos1052Z11Force58321With862117

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private def scenario (i : Fin 4) (P : Finset ℕ) : Prop :=
  if i = 0 then 153337 ∈ P
  else if i = 1 then 166237 ∈ P ∧ 452881 ∉ P
  else if i = 2 then 452881 ∈ P
  else 153337 ∉ P ∧ 166237 ∉ P

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight332473 : ℚ := W 332473 * B 2659783
private def weight166237 : ℚ := W 166237 * weight332473

private def weight1783 (i : Fin 4) : ℚ :=
  if i = 0 ∨ i = 2 then W 1783 else W 1783 * weight228223

private def weight1933 (i : Fin 4) : ℚ :=
  if i = 1 then W 1933 else W 1933 * B 7472977

private def weight43 (i : Fin 4) : ℚ :=
  W 43 * if i = 0 ∨ i = 2 then B 153337
    else if i = 1 then weight166237 else B 228243

private def weight (i : Fin 4) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783 i)
  else if p = 223 then W 223 * weight1783 i
  else if p = 1783 then weight1783 i
  else if p = 43 then weight43 i
  else if p = 127 then W 127 * B (if i = 1 then 676147 else 452881)
  else if p = 241 then W 241 * B 493567
  else if p = 967 then W 967 * weight1933 i
  else if p = 1933 then weight1933 i
  else if p = 228223 then weight228223
  else if p = 166237 then weight166237
  else if p = 332473 then weight332473
  else if p = 117127 then W 117127 * B 5153587
  else if p = 131071 then W 131071 * B 4194271
  else B p

private theorem weight_bounds (i : Fin 4) {p : ℕ} (hp : 2 ≤ p) :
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
  by_cases hc228223 : p = 228223
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc166237 : p = 166237
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc332473 : p = 332473
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc117127 : p = 117127
  · subst p
    fin_cases i <;> decide +kernel
  by_cases hc131071 : p = 131071
  · subst p
    fin_cases i <;> decide +kernel
  have hw : weight i p = B p := by
    simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc228223, hc166237, hc332473, hc117127, hc131071, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {i : Fin 4} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight i c) : W c * weight i p ≤ weight i c := by
  have hp' := (weight_bounds i (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def omitted : Finset ℕ := {8191, 5323}

private def leafWeight (i : Fin 4) (p : ℕ) : ℚ :=
  if p ∈ omitted then 1 else weight i p

private theorem leafWeight_one (i : Fin 4) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight i p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds i hp).1

private def leafCap (i : Fin 4) : ℚ :=
  let β := leafWeight i
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) *
  ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)

private theorem seed_cap_lt_two (i : Fin 4) :
    (1 + 1 / (2 : ℚ) ^ 38) * (1 + 1 / (11 : ℚ) ^ 10) * leafCap i < 2 := by
  fin_cases i <;> decide +kernel

private theorem exclude_case (i : Fin 4) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 38 ≤ m) (he : 10 ≤ e)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P)
    (hMin : ∀ p ∈ P, p ∉ core → 117127 ≤ p) (hScenario : scenario i P) : False := by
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
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight i c ≠ B c → W c * weight i p ≤ weight i c := by
    intro p hp c _ hd hmin hne
    have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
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
      · have eq := F3 1783 (by decide) (by decide) (by decide) p hp 153337 hScenario hd (by decide)
        rw [eq] at hmin
        exact (by decide : ¬ 1783 ≤ 43).elim
          (hmin 43 (by decide) (by decide) (by decide) (by decide))
      · rcases assigned_source1783_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
        · decide +kernel
        · exact far (by decide) hlo (by decide +kernel)
      · have eq := F3 1783 (by decide) (by decide) (by decide) p hp 452881 hScenario hd (by decide)
        rw [eq] at hmin
        exact (by decide : ¬ 1783 ≤ 127).elim
          (hmin 127 (by decide) (by decide) (by decide) (by decide))
      · rcases assigned_source1783_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
        · decide +kernel
        · exact far (by decide) hlo (by decide +kernel)
    by_cases hc43 : c = 43
    · subst c
      fin_cases i
      · have eq := F3 43 (by decide) (by decide) (by decide) p hp 153337 hScenario hd (by decide)
        rw [eq]
        decide +kernel
      · have h166237 : 166237 ∈ P := (show 166237 ∈ P ∧ 452881 ∉ P from hScenario).1
        have eq := F3 43 (by decide) (by decide) (by decide) p hp 166237 h166237 hd (by decide)
        rw [eq]
        decide +kernel
      · have hlo : 153337 ≤ p := by
          rcases assigned_source43_cases hP E he4 hC hMin hp hd hmin with rfl | rfl | h
          · decide
          · decide
          · omega
        exact far (by decide) hlo (by decide +kernel)
      · have hNo : 153337 ∉ P ∧ 166237 ∉ P := hScenario
        have hlo : 228243 ≤ p := by
          rcases assigned_source43_cases hP E he4 hC hMin hp hd hmin with rfl | rfl | h
          · exact (hNo.1 hp).elim
          · exact (hNo.2 hp).elim
          · exact h
        exact far (by decide) hlo (by decide +kernel)
    by_cases hc127 : c = 127
    · subst c
      have hs := (branch223_cutoffs_of_balance hP hm4 he4 h223 E).2 p hp hd
      have hlo := hs.resolve_left (fun eq => h240283 (eq ▸ hp))
      fin_cases i
      · exact far (by decide) hlo (by decide +kernel)
      · have hNo : 452881 ∉ P := (show 166237 ∈ P ∧ 452881 ∉ P from hScenario).2
        exact far (by decide)
          (assigned_source127_ge hP E (fun q hq hout => (by decide : 82903 ≤ 117127).trans
            (hMin q hq hout)) hNo hp hd hmin) (by decide +kernel)
      · exact far (by decide) hlo (by decide +kernel)
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc241 : c = 241
    · subst c
      exact far (by decide) (assigned_source241_ge hP E hMin hp hd hmin)
        (by fin_cases i <;> decide +kernel)
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      rw [eq]
      fin_cases i <;> decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      have hlo := assigned_source1933_ge (hP p hp).1 (hP p hp).2 hd hmin
      fin_cases i
      · exact far (by decide) hlo (by decide +kernel)
      · have h166237 : 166237 ∈ P := (show 166237 ∈ P ∧ 452881 ∉ P from hScenario).1
        have eq := F3 1933 (by decide) (by decide) (by decide) p hp 166237 h166237 hd (by decide)
        rw [eq] at hmin
        exact (by decide : ¬ 1933 ≤ 43).elim
          (hmin 43 (by decide) (by decide) (by decide) (by decide))
      · exact far (by decide) hlo (by decide +kernel)
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc166237 : c = 166237
    · subst c
      rcases assigned_source166237_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · fin_cases i <;> decide +kernel
      · exact far (by decide) hlo (by fin_cases i <;> decide +kernel)
    by_cases hc332473 : c = 332473
    · subst c
      exact far (by decide) (assigned_source332473_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by fin_cases i <;> decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by fin_cases i <;> decide +kernel)
    by_cases hc117127 : c = 117127
    · subst c
      exact far (by decide) (three_assigned_source_bounds (hP p hp).1 (hP p hp).2
        (Or.inr (Or.inr rfl)) hd hmin') (by fin_cases i <;> decide +kernel)
    by_cases hc131071 : c = 131071
    · subst c
      exact far (by decide) (assigned131071_ge (hP p hp).1 (hP p hp).2 hd hmin')
        (by fin_cases i <;> decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43,
      hc127, hc241, hc967, hc1933, hc166237, hc332473, hc228223, hc117127, hc131071, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight i)
      (fun p hp => weight_bounds i (hP p hp).1.two_le) hstep
  have hOmitted : ∀ p ∈ omitted, p < 117127 ∧ p ∉ core := by decide
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight i p = weight i p := by
    have hnot : p ∉ omitted := by
      intro hmem
      obtain ⟨hSmall, hOut⟩ := hOmitted p hmem
      exact (not_le_of_gt hSmall) (hMin p (hLP hp) hOut)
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
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 38 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 38) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds i (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two i)

/-- Under H1's balance with 1783 present and 240283 absent,
117127 cannot be the least simple prime outside the core. -/
theorem impossible_of_minimum {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P) (h117127 : 117127 ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → 117127 ≤ p) : False := by
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hTwo : 2 ^ 37 ∣ ∏ q ∈ insert 117127 core, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 9 ∣ ∏ q ∈ insert 117127 core, (q + 1) := by decide +kernel
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1)
    (Finset.insert_subset h117127 hC)
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hm38 : 38 ≤ m := by omega
  have he10 : 10 ≤ e := by omega
  by_cases h153337 : 153337 ∈ P
  · exact exclude_case 0 hP E hm38 he10 hm4 he4 hC h240283 hMin h153337
  by_cases h452881 : 452881 ∈ P
  · exact exclude_case 2 hP E hm38 he10 hm4 he4 hC h240283 hMin h452881
  by_cases h166237 : 166237 ∈ P
  · exact exclude_case 1 hP E hm38 he10 hm4 he4 hC h240283 hMin
      (show 166237 ∈ P ∧ 452881 ∉ P from ⟨h166237, h452881⟩)
  · exact exclude_case 3 hP E hm38 he10 hm4 he4 hC h240283 hMin
      (show 153337 ∉ P ∧ 166237 ∉ P from ⟨h153337, h166237⟩)

end OMA.Erdos1052Z11Exclude117127Minimum
