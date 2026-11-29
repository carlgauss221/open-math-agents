import Erdos1052Z11Required524287At228223Second
import Erdos1052Z11Required1048573At240283
import Erdos1052Z11FourthAt228223Second
import Erdos1052Z11FifthAfter676147At228223Second
import Erdos1052Z11Exclude979423At228223Second
import Erdos1052Z11Require1331923At933151Fourth
import Erdos1052Z11RequiredDivisorsAfter676147
import Erdos1052Z11Close1048573Fourth
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11RequireSmallDivisorsAfter676147

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum
  (core assigned_source30271_cases)
open OMA.Erdos1052Z11FourthAt228223Second (coreWith524287)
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
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287
open private assigned10307263_ge from Erdos1052Z11Require1331923At933151Fourth
open private assigned1283083_ge from Erdos1052Z11Close1048573Fourth
open private smooth_source_cases from Erdos1052Z11SourceCutsAt82903
open OMA.Erdos1052Z11FifthAfter676147At228223Second (fifth_exists_below)
open OMA.Erdos1052Z11FifthAfter676147At228223Second (coreAfter676147)
open OMA.Erdos1052Z11SmallPrimesAfter228223And524287 (additional_below_1500000_of_minimum candidates)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

private def weight30271 : ℚ := W 30271 * B 15498751

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight1783 : ℚ := W 1783 * weight228223

private def weight10818343 : ℚ := W 10818343 * B 692373951
private def weight1352293 : ℚ := W 1352293 * weight10818343
private def weight676147 : ℚ := W 676147 * weight1352293
private def weight1283083 : ℚ := W 1283083 * B 10264663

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
  else if p = 241 then W 241 * weight1283083
  else if p = 967 then W 967 * (W 1933 * B 7472977)
  else if p = 1933 then W 1933 * B 7472977
  else if p = 30271 then weight30271
  else if p = 228223 then weight228223
  else if p = 524287 then W 524287 * B 16777183
  else if p = 676147 then weight676147
  else if p = 1283083 then weight1283083
  else if p = 1352293 then weight1352293
  else if p = 10818343 then weight10818343
  else if p = 10307263 then W 10307263 * B 453519571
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
  by_cases hp676147 : p = 676147
  · subst p
    decide +kernel
  by_cases hp1283083 : p = 1283083
  · subst p
    decide +kernel
  by_cases hp1352293 : p = 1352293
  · subst p
    decide +kernel
  by_cases hp10818343 : p = 10818343
  · subst p
    decide +kernel
  by_cases hp10307263 : p = 10307263
  · subst p
    decide +kernel
  simp only [weight, hp3, hp5, hp31, hp61, hp7, hp223, hp1783, hp43, hp127, hp241,
    hp967, hp1933, hp30271, hp228223, hp524287, hp676147, hp1283083, hp1352293, hp10818343, hp10307263, if_false]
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
    (1 + 1 / (2 : ℚ) ^ 70) * (1 + 1 / (11 : ℚ) ^ 10) * leafCap < 2 := by
  decide +kernel

private def witness1352293 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 8 => 3
  | 11 => 3
  | _ => 0

private theorem source1352293_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1352293 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 1352293 ≤ q) :
    p = 10818343 ∨ 43273375 ≤ p := by
  have h := smooth_source_cases (N := 16) (witness := witness1352293)
    (exceptions := ({10818343} : Finset ℕ))
    hp hp2 (by decide +kernel) hd (by decide +kernel) (by decide +kernel) hmin (by decide +kernel)
  exact h.imp Finset.mem_singleton.mp id

private def witness10818343 : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | 4 => 6577
  | 8 => 3
  | 11 => 3
  | 16 => 5
  | 22 => 7
  | _ => 0

private theorem assigned10818343_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 10818343 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 10818343 ≤ q) :
    692373951 ≤ p := by
  have h := smooth_source_cases (N := 32) (witness := witness10818343) (exceptions := (∅ : Finset ℕ))
    hp hp2 (by decide +kernel) hd (by decide +kernel) (by decide +kernel) hmin (by decide +kernel)
  exact h.resolve_left (by simp)

private theorem exclude_case {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 70 ≤ m) (he : 10 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h228223 : 228223 ∈ P)
    (h676 : 676147 ∈ P) (h1352293 : 1352293 ∈ P) (h1283083 : 1283083 ∈ P)
    (hNo1048573 : 1048573 ∉ P) (hNo1331923 : 1331923 ∉ P)
    (hMinSecond : ∀ p ∈ P, p ∉ core → 228223 ≤ p) :
    False := by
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
      have eq := F3 127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 676147 h676 hd (by decide +kernel)
      subst p
      decide +kernel
    by_cases hc241 : c = 241
    · subst c
      have eq := F3 241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        p hp 1283083 h1283083 hd (by decide +kernel)
      subst p
      decide +kernel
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
      · exact (hNo1331923 hp).elim
      · exact far (by decide +kernel) hlo (by decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide +kernel) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by decide +kernel)
    by_cases hc524287 : c = 524287
    · subst c
      rcases assigned_source_524287 (hP p hp).1 (hP p hp).2 hd hmin' with rfl | hlo
      · exact (hNo1048573 hp).elim
      · exact far (by decide +kernel) hlo (by decide +kernel)
    by_cases hc676147 : c = 676147
    · subst c
      have eq := F3 676147 (hP _ h676).1 (by decide +kernel) (by decide +kernel)
        p hp 1352293 h1352293 hd (by decide +kernel)
      subst p
      decide +kernel
    by_cases hc1352293 : c = 1352293
    · subst c
      rcases source1352293_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide +kernel) hlo (by decide +kernel)
    by_cases hc10818343 : c = 10818343
    · subst c
      exact far (by decide +kernel) (assigned10818343_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc1283083 : c = 1283083
    · subst c
      exact far (by decide +kernel) (assigned1283083_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc10307263 : c = 10307263
    · subst c
      exact far (by decide +kernel) (assigned10307263_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc228223, hc524287, hc676147, hc1283083, hc1352293, hc10818343, hc10307263, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight)
      (fun p hp => weight_bounds (hP p hp).1.two_le) hstep
  have hOmitted : ∀ p ∈ omitted, p < 228223 ∧ p ∉ core := by decide
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight p = weight p := by
    have hnot : p ∉ omitted := by
      intro hmem
      obtain ⟨hsmall, hout⟩ := hOmitted p hmem
      exact (not_le_of_gt hsmall) (hMinSecond p (hLP hp) hout)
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
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 70 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 70) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two)

/-- In the branch with 676147 fourth after 30271, 228223 and 524287,
at least one of the three listed simple primes must occur. -/
theorem required_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (hC : core ⊆ P) (h228223 : 228223 ∈ P)
    (h240283 : 240283 ∉ P) (hNo493567 : 493567 ∉ P) (h676147 : 676147 ∈ P)
    (hMinSecond : ∀ p ∈ P, p ∉ core → 228223 ≤ p) :
    933151 ∈ P ∨ 1048573 ∈ P ∨ 1331923 ∈ P := by
  by_contra! hAbsent
  obtain ⟨q, hq, _, _, hqCase, hLeast⟩ :=
    OMA.Erdos1052Z11ThirdAfter30271And228223.third_additional_cases_of_balance
      hP E hm4 he4 h13 hC h240283 h228223 hMinSecond
  have hqEq : q = 524287 := hqCase.resolve_left (fun h => hNo493567 (h ▸ hq))
  have h524287 : 524287 ∈ P := hqEq ▸ hq
  have hMinThird (p : ℕ) (hp : p ∈ P) (hout : p ∉ core) (hne : p ≠ 228223) :
      524287 ≤ p := hqEq ▸ hLeast p hp hout hne
  have hNo979423 := OMA.Erdos1052Z11Exclude979423At228223Second.exclude_979423
    hP E hm4 he4 h13 hC h228223 h524287 hMinSecond
  have hDisj := OMA.Erdos1052Z11RequiredDivisorsAfter676147.required_of_balance
    hP E hm4 he4 h13 hC h228223 h240283 hNo493567 h676147 hMinSecond
  have h1352293 : 1352293 ∈ P := (hDisj.resolve_left hAbsent.2.1).resolve_left hAbsent.2.2
  obtain ⟨p, hp, hOut, hlt⟩ := fifth_exists_below hP E hm4 he4 hC h228223 h524287 h676147
  have hOut' : p ∉ coreWith524287 := fun h => hOut (Finset.mem_insert_of_mem h)
  have hCases := additional_below_1500000_of_minimum hP E hm4 he4 hC h240283 hMinThird hp hOut'
    (hlt.trans (by decide +kernel))
  have h1283083 : 1283083 ∈ P := by
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hCases
    rcases hCases with eq | eq | eq | eq | eq | eq | eq
    · exact (hOut (eq.symm ▸ (by decide +kernel : 676147 ∈ coreAfter676147))).elim
    · exact (hAbsent.1 (eq ▸ hp)).elim
    · exact (hNo979423 (eq ▸ hp)).elim
    · exact (hAbsent.2.1 (eq ▸ hp)).elim
    · exact eq ▸ hp
    · exact (hAbsent.2.2 (eq ▸ hp)).elim
    · exact ((by decide +kernel : ¬ (1352293 : ℕ) < 1331924) (eq ▸ hlt)).elim
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide +kernel : Nat.Prime 11) (by decide +kernel) E hm4).2.2.2
    exact (by decide +kernel : (11 : ℕ) ≠ 5) (h3 11 hp (by decide +kernel))
  have hLargeCore : coreAfter676147 ⊆ P :=
    Finset.insert_subset h676147 (Finset.insert_subset h524287 (Finset.insert_subset h228223 hC))
  have hTwo : 2 ^ 68 ∣ ∏ q ∈ coreAfter676147, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 9 ∣ ∏ q ∈ coreAfter676147, (q + 1) := by decide +kernel
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hLargeCore
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hm70 : 70 ≤ m := by omega
  have he10 : 10 ≤ e := by omega
  exact exclude_case hP E hm70 he10 hm4 he4 hC h228223 h676147 h1352293 h1283083
    hAbsent.2.1 hAbsent.2.2 hMinSecond

end OMA.Erdos1052Z11RequireSmallDivisorsAfter676147
