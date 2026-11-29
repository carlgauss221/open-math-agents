import Erdos1052Z11Required4194271At240283
import Erdos1052Z11SourceCutsAt82903
import Erdos1052Z11Require1331923At933151Fourth
import Erdos1052Z11SourcesAt5722111Minimum
import Erdos1052Z11Exclude7855711At493567Third
import Erdos1052Z11Source127At7496191Minimum
import Erdos1052Z11ExcludeTwoLargestWith9811
import Erdos1052Z11Required524287At228223Second
import Erdos1052Z11Required1048573At240283
import Erdos1052Z11SmallPrimesAfter228223And524287
import Erdos1052Z11Source127After1331923
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Require2704591At933151Fourth

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum
  (core assigned_source30271_cases assigned_source1331923_ge)
open OMA.Erdos1052Z11Required1048573At240283 (assigned_source_524287)
open OMA.Erdos1052Z11AssignedSourcesAt240283 (assigned_source_228223)
open OMA.Erdos1052Z11Assigned1783And1933 (assigned_source1933_ge)
open OMA.Erdos1052Z11FineLeavesFirstLayer (fineRemainder)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private assigned1866301_ge assigned10307263_ge from Erdos1052Z11Require1331923At933151Fourth
open OMA.Erdos1052Z11SourceCutsAt30271Minimum (assigned_source1331923_ge)
open OMA.Erdos1052Z11SourcesAt5722111Minimum (assigned_source5722111_ge)
open OMA.Erdos1052Z11Exclude7855711At493567Third (assigned_source7855711_ge)
open OMA.Erdos1052Z11Source127At7496191Minimum (assigned_source10801603_ge)
open OMA.Erdos1052Z11Required4194271At240283 (assigned_source_1048573)
open private source933151_cutoff from Erdos1052Z11ExcludeTwoLargestWith9811
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (enlargedCore)
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private def weight1331923 : ℚ := W 1331923 * B 681944575
private def weight30271 : ℚ := W 30271 * weight1331923

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight1783 : ℚ := W 1783 * weight228223

private def weight5722111 : ℚ := W 5722111 * B 366215103
private def weight7855711 : ℚ := W 7855711 * B 125691375
private def weight10801603 : ℚ := W 10801603 * B 172825647

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783)
  else if p = 223 then W 223 * weight1783
  else if p = 1783 then weight1783
  else if p = 43 then W 43 * weight30271
  else if p = 127 then W 127 * weight5722111
  else if p = 241 then W 241 * (W 933151 * (W 1866301 * B 1313875903))
  else if p = 933151 then W 933151 * (W 1866301 * B 1313875903)
  else if p = 1866301 then W 1866301 * B 1313875903
  else if p = 967 then W 967 * (W 1933 * B 7472977)
  else if p = 1933 then W 1933 * B 7472977
  else if p = 30271 then weight30271
  else if p = 228223 then weight228223
  else if p = 524287 then W 524287 * (W 1048573 * B 46137211)
  else if p = 1048573 then W 1048573 * B 46137211
  else if p = 10307263 then W 10307263 * B 453519571
  else if p = 1331923 then weight1331923
  else if p = 5722111 then weight5722111
  else if p = 7855711 then weight7855711
  else if p = 10801603 then weight10801603
  else B p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight p ∧ weight p ≤ B p := by
  by_cases hp3 : p = 3
  · subst p
    decide +kernel
  by_cases hp5 : p = 5
  · subst p
    decide +kernel
  by_cases hp31 : p = 31
  · subst p
    decide +kernel
  by_cases hp61 : p = 61
  · subst p
    decide +kernel
  by_cases hp7 : p = 7
  · subst p
    decide +kernel
  by_cases hp223 : p = 223
  · subst p
    decide +kernel
  by_cases hp1783 : p = 1783
  · subst p
    decide +kernel
  by_cases hp43 : p = 43
  · subst p
    decide +kernel
  by_cases hp127 : p = 127
  · subst p
    decide +kernel
  by_cases hp241 : p = 241
  · subst p
    decide +kernel
  by_cases hp967 : p = 967
  · subst p
    decide +kernel
  by_cases hp1933 : p = 1933
  · subst p
    decide +kernel
  by_cases hp30271 : p = 30271
  · subst p
    decide +kernel
  by_cases hp228223 : p = 228223
  · subst p
    decide +kernel
  by_cases hp524287 : p = 524287
  · subst p
    decide +kernel
  by_cases hp1048573 : p = 1048573
  · subst p
    decide +kernel
  by_cases hp10307263 : p = 10307263
  · subst p
    decide +kernel
  by_cases hp933151 : p = 933151
  · subst p
    decide +kernel
  by_cases hp1866301 : p = 1866301
  · subst p
    decide +kernel
  by_cases hp1331923 : p = 1331923
  · subst p
    decide +kernel
  by_cases hp5722111 : p = 5722111
  · subst p
    decide +kernel
  by_cases hp7855711 : p = 7855711
  · subst p
    decide +kernel
  by_cases hp10801603 : p = 10801603
  · subst p
    decide +kernel
  simp only [weight, hp3, hp5, hp31, hp61, hp7, hp223, hp1783, hp43, hp127, hp241,
    hp967, hp1933, hp30271, hp1048573, hp10307263, hp228223, hp524287, hp933151, hp1866301, hp1331923, hp5722111, hp7855711, hp10801603, if_false]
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
  ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)

private theorem seed_cap_lt_two :
    (1 + 1 / (2 : ℚ) ^ 66) * (1 + 1 / (11 : ℚ) ^ 10) * leafCap < 2 := by
  decide +kernel

private theorem exclude_case {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 66 ≤ m) (he : 10 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hLargeCore : enlargedCore ⊆ P) (h933151 : 933151 ∈ P)
    (hNo2704591 : 2704591 ∉ P)
    (hSources : ∀ p ∈ P, 127 ∣ p + 1 →
      p = 2704591 ∨ p = 5722111 ∨ p = 7855711 ∨ p = 10801603 ∨ 12000000 ≤ p)
    (hMin : ∀ q ∈ P, q ∉ core → q ≠ 228223 → 524287 ≤ q) : False := by
  have hC : core ⊆ P := fun _ h => hLargeCore (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have h228223 : 228223 ∈ P := hLargeCore (by decide +kernel)

  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5 : 5 ∈ P := hC (by decide +kernel : 5 ∈ core)
  have h61 : 61 ∈ P := hC (by decide +kernel : 61 ∈ core)
  have h223 : 223 ∈ P := hC (by decide +kernel : 223 ∈ core)
  have h1783 : 1783 ∈ P := hC (by decide +kernel : 1783 ∈ core)
  have h1933 : 1933 ∈ P := hC (by decide +kernel : 1933 ∈ core)
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h30271 : 30271 ∈ P := hC (by decide +kernel : 30271 ∈ core)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c _ hd hmin hne
    have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 5 h5 hd (by decide +kernel)
      subst p
      decide +kernel
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 61 h61 hd (by decide +kernel)
      subst p
      decide +kernel
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide +kernel) (by decide +kernel) (by decide +kernel) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 223 h223 hd (by decide +kernel)
      subst p
      decide +kernel
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 1783 h1783 hd (by decide +kernel)
      subst p
      decide +kernel
    by_cases hc1783 : c = 1783
    · subst c
      have eq := F3 1783 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 228223 h228223 hd (by decide +kernel)
      rw [eq]
      decide +kernel
    by_cases hc43 : c = 43
    · subst c
      have eq := F3 43 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 30271 h30271 hd (by decide +kernel)
      rw [eq]
      decide +kernel
    by_cases hc127 : c = 127
    · subst c
      rcases hSources p hp hd with rfl | rfl | rfl | rfl | hlo
      · exact (hNo2704591 hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact far (by decide +kernel) hlo (by decide +kernel)
    by_cases hc241 : c = 241
    · subst c
      have eq := F3 241 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 933151 h933151 hd (by decide +kernel)
      rw [eq]
      decide +kernel
    by_cases hc933151 : c = 933151
    · subst c
      rcases source933151_cutoff (hP p hp).1 (hP p hp).2 hd with rfl | hlo
      · decide +kernel
      · exact far (N := 7465207) (by decide +kernel) hlo (by decide +kernel)
    by_cases hc1866301 : c = 1866301
    · subst c
      exact far (N := 1313875903) (by decide +kernel)
        (assigned1866301_ge (hP p hp).1 (hP p hp).2 hd hmin) (by decide +kernel)
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp 1933 h1933 hd (by decide +kernel)
      rw [eq]
      decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      exact far (by decide +kernel) (assigned_source1933_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc30271 : c = 30271
    · subst c
      rcases assigned_source30271_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide +kernel) hlo (by decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide +kernel) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by decide +kernel)
    by_cases hc524287 : c = 524287
    · subst c
      rcases assigned_source_524287 (hP p hp).1 (hP p hp).2 hd hmin' with rfl | hlo
      · decide +kernel
      · exact far (by decide +kernel) hlo (by decide +kernel)
    by_cases hc1048573 : c = 1048573
    · subst c
      exact far (by decide +kernel) (assigned_source_1048573 (hP p hp).1 (hP p hp).2 hd hmin')
        (by decide +kernel)
    by_cases hc10307263 : c = 10307263
    · subst c
      exact far (by decide +kernel) (assigned10307263_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc1331923 : c = 1331923
    · subst c
      exact far (by decide +kernel) (assigned_source1331923_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc5722111 : c = 5722111
    · subst c
      exact far (by decide +kernel) (assigned_source5722111_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc7855711 : c = 7855711
    · subst c
      exact far (by decide +kernel) (assigned_source7855711_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc10801603 : c = 10801603
    · subst c
      exact far (by decide +kernel) (assigned_source10801603_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc1048573, hc10307263, hc228223, hc524287, hc933151, hc1866301, hc1331923, hc5722111, hc7855711, hc10801603, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight)
      (fun p hp => weight_bounds (hP p hp).1.two_le) hstep
  have hOmitted : ∀ p ∈ omitted, p < 524287 ∧ p ∉ core ∧ p ≠ 228223 := by decide
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight p = weight p := by
    have hnot : p ∉ omitted := by
      intro hmem
      obtain ⟨hsmall, hout, hne⟩ := hOmitted p hmem
      exact (not_le_of_gt hsmall) (hMin p (hLP hp) hout hne)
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
  have hZ := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product (leafWeight) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one (by decide +kernel)) (leafWeight_one (by decide +kernel))
    (leafWeight_one (by decide +kernel)) (leafWeight_one (by decide +kernel))
    (leafWeight_one (by decide +kernel)) (leafWeight_one (by decide +kernel))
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
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 66 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 66) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two)

/-- If the first four additional primes in this branch are 30271,
228223, 524287 and 933151, then 2704591 occurs. -/
theorem required_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (hC : core ⊆ P) (h228223 : 228223 ∈ P) (h240283 : 240283 ∉ P)
    (hNo493567 : 493567 ∉ P) (h933151 : 933151 ∈ P)
    (hMinSecond : ∀ p ∈ P, p ∉ core → 228223 ≤ p)
    (hMinFourth : ∀ p ∈ P, p ∉ enlargedCore → 933151 ≤ p) : 2704591 ∈ P := by
  obtain ⟨q, hq, _, _, hqCase, hLeast⟩ :=
    OMA.Erdos1052Z11ThirdAfter30271And228223.third_additional_cases_of_balance
      hP E hm4 he4 h13 hC h240283 h228223 hMinSecond
  have hqEq : q = 524287 := hqCase.resolve_left (fun h => hNo493567 (h ▸ hq))
  have h524287 : 524287 ∈ P := hqEq ▸ hq
  have hMinThird (p : ℕ) (hp : p ∈ P) (hOut : p ∉ core) (hNe : p ≠ 228223) :
      524287 ≤ p := hqEq ▸ hLeast p hp hOut hNe
  have hLargeCore : enlargedCore ⊆ P := Finset.insert_subset h524287 (Finset.insert_subset h228223 hC)
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow hd))
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hTwo : 2 ^ 66 ∣ ∏ r ∈ enlargedCore, (r + 1) := by decide +kernel
  have hEleven : 11 ^ 6 ∣ ∏ r ∈ enlargedCore, (r + 1) := by decide +kernel
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r + 1) hLargeCore
  obtain ⟨hm66, he6⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have he10 : 10 ≤ e := by
    by_contra! hsmall
    have eq : e = 6 := by omega
    obtain ⟨_, _, _, _, _, _, F7, _⟩ := facts hP hK E
    have hd : 13 ∣ 1 + 11 ^ e := eq.symm ▸ (by decide : 13 ∣ 1 + 11 ^ 6)
    exact h13 (F7 13 (by decide) (by decide) (by decide) hd)
  have h1331923 := OMA.Erdos1052Z11Require1331923At933151Fourth.required_of_balance
    hP E hm4 he4 h13 hC h228223 h240283 hNo493567 h933151 hMinSecond hMinFourth
  by_contra hNo2704591
  exact exclude_case hP E hm66 he10 hm4 he4 hLargeCore h933151 hNo2704591
    (fun _ hp hd => OMA.Erdos1052Z11Source127After1331923.source127_cases
      hP E hm4 he4 hLargeCore h933151 h1331923 hMinThird hMinFourth hp hd) hMinThird

end OMA.Erdos1052Z11Require2704591At933151Fourth
