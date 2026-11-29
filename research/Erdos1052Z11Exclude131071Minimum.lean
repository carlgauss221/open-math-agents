import Erdos1052Z11FourMinimaWithout240283
import Erdos1052Z11Source241WithLargeMinimum
import Erdos1052Z11AssignedSourcesAt240283
import Erdos1052Z11RequiredExponents
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Exclude131071Minimum

open scoped BigOperators
open OMA.Erdos1052Z11Without240283 (core)
open OMA.Erdos1052Z11Source241WithLargeMinimum (assigned_source241_ge)
open OMA.Erdos1052Z11SourceCutsAt82903 (assigned_source1783_cases)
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

private def extraCut (keep117127 : Bool) : ℕ := if keep117127 then 117127 else 131071

private def binaryCut (keep117127 : Bool) : ℕ := if keep117127 then 38 else 22
private def elevenCut (keep117127 : Bool) : ℕ := if keep117127 then 10 else 6

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight1783 : ℚ := W 1783 * weight228223

private def weight (keep117127 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783)
  else if p = 223 then W 223 * weight1783
  else if p = 1783 then weight1783
  else if p = 43 then W 43 * B (extraCut keep117127)
  else if p = 127 then W 127 * B 452881
  else if p = 241 then W 241 * B 493567
  else if p = 967 then W 967 * (W 1933 * B 7472977)
  else if p = 1933 then W 1933 * B 7472977
  else if p = 228223 then weight228223
  else if p = 117127 then W 117127 * B 5153587
  else if p = 131071 then W 131071 * B 4194271
  else B p

private theorem weight_bounds (keep117127 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight keep117127 p ∧ weight keep117127 p ≤ B p := by
  by_cases hc3 : p = 3
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc5 : p = 5
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc31 : p = 31
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc61 : p = 61
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc7 : p = 7
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc223 : p = 223
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc1783 : p = 1783
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc43 : p = 43
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc127 : p = 127
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc241 : p = 241
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc967 : p = 967
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc1933 : p = 1933
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc228223 : p = 228223
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc117127 : p = 117127
  · subst p
    cases keep117127 <;> decide +kernel
  by_cases hc131071 : p = 131071
  · subst p
    cases keep117127 <;> decide +kernel
  have hw : weight keep117127 p = B p := by
    simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc228223, hc117127, hc131071, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {keep117127 : Bool} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight keep117127 c) : W c * weight keep117127 p ≤ weight keep117127 c := by
  have hp' := (weight_bounds keep117127 (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def omitted (keep117127 : Bool) : Finset ℕ :=
  if keep117127 then {8191, 5323, 131071} else {8191, 5323, 117127}

private def leafWeight (keep117127 : Bool) (p : ℕ) : ℚ :=
  if p ∈ omitted keep117127 then 1 else weight keep117127 p

private theorem leafWeight_one (keep117127 : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight keep117127 p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds keep117127 hp).1

private def leafCap (keep117127 : Bool) : ℚ :=
  let β := leafWeight keep117127
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) *
  ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)

private theorem seed_cap_lt_two (keep117127 : Bool) :
    (1 + 1 / (2 : ℚ) ^ (binaryCut keep117127)) * (1 + 1 / (11 : ℚ) ^ (elevenCut keep117127)) * leafCap keep117127 < 2 := by
  cases keep117127 <;> decide +kernel

private theorem exclude_case (keep117127 : Bool) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : binaryCut keep117127 ≤ m) (he : elevenCut keep117127 ≤ e)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P)
    (hMin : ∀ p ∈ P, p ∉ core → extraCut keep117127 ≤ p)
    (hno131071 : keep117127 = true → 131071 ∉ P) : False := by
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
  have h117127 : ∀ p ∈ P, p ∉ core → 117127 ≤ p := fun p hp hout =>
    (by cases keep117127 <;> decide : 117127 ≤ extraCut keep117127).trans (hMin p hp hout)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight keep117127 c ≠ B c → W c * weight keep117127 p ≤ weight keep117127 c := by
    intro p hp c _ hd hmin hne
    have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      cases keep117127 <;> decide +kernel
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
      subst p
      cases keep117127 <;> decide +kernel
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      cases keep117127 <;> decide +kernel
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 h1783 hd (by decide)
      subst p
      cases keep117127 <;> decide +kernel
    by_cases hc1783 : c = 1783
    · subst c
      rcases assigned_source1783_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · cases keep117127 <;> decide +kernel
      · exact far (by decide) hlo (by cases keep117127 <;> decide +kernel)
    by_cases hc43 : c = 43
    · subst c
      have hNotCoreSource : ∀ q ∈ core, ¬ 43 ∣ q + 1 := by decide
      have hlo := hMin p hp (fun hOn => hNotCoreSource p hOn hd)
      exact far (by cases keep117127 <;> decide) hlo (by cases keep117127 <;> decide +kernel)
    by_cases hc127 : c = 127
    · subst c
      have hs := (branch223_cutoffs_of_balance hP hm4 he4 h223 E).2 p hp hd
      have hlo := hs.resolve_left (fun eq => h240283 (eq ▸ hp))
      exact far (by decide) hlo (by cases keep117127 <;> decide +kernel)
    by_cases hc241 : c = 241
    · subst c
      exact far (by decide) (assigned_source241_ge hP E h117127 hp hd hmin)
        (by cases keep117127 <;> decide +kernel)
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      rw [eq]
      cases keep117127 <;> decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      exact far (by decide) (assigned_source1933_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by cases keep117127 <;> decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by cases keep117127 <;> decide +kernel)
    by_cases hc117127 : c = 117127
    · subst c
      exact far (by decide) (three_assigned_source_bounds (hP p hp).1 (hP p hp).2
        (Or.inr (Or.inr rfl)) hd hmin') (by cases keep117127 <;> decide +kernel)
    by_cases hc131071 : c = 131071
    · subst c
      exact far (by decide) (assigned131071_ge (hP p hp).1 (hP p hp).2 hd hmin')
        (by cases keep117127 <;> decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43,
      hc127, hc241, hc967, hc1933, hc228223, hc117127, hc131071, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight keep117127)
      (fun p hp => weight_bounds keep117127 (hP p hp).1.two_le) hstep
  have hNotOmitted (p : ℕ) (hp : p ∈ P) : p ∉ omitted keep117127 := by
    cases keep117127
    · intro hIn
      have hCases : p = 8191 ∨ p = 5323 ∨ p = 117127 := by simpa [omitted] using hIn
      rcases hCases with rfl | rfl | rfl <;>
        exact (by decide : ¬ 131071 ≤ _) (hMin _ hp (by decide))
    · intro hIn
      have hCases : p = 8191 ∨ p = 5323 ∨ p = 131071 := by simpa [omitted] using hIn
      rcases hCases with rfl | rfl | rfl
      · exact (by decide : ¬ 117127 ≤ 8191) (hMin _ hp (by decide))
      · exact (by decide : ¬ 117127 ≤ 5323) (hMin _ hp (by decide))
      · exact hno131071 rfl hp
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight keep117127 p = weight keep117127 p := by
    simp only [leafWeight, if_neg (hNotOmitted p (hLP hp))]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight keep117127 p ∧ leafWeight keep117127 p ≤ B p :=
    ⟨leafWeight_one keep117127 (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (weight_bounds keep117127 (hLp p hp).1.two_le).2⟩
  have hM := mersenne_product_with524287 (leafWeight keep117127) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one keep117127 (p := p) hp)
  have hZ := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product (leafWeight keep117127) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one keep117127 (by decide)) (leafWeight_one keep117127 (by decide))
    (leafWeight_one keep117127 (by decide)) (leafWeight_one keep117127 (by decide))
    (leafWeight_one keep117127 (by decide)) (leafWeight_one keep117127 (by decide))
  have hsplit : ∏ p ∈ L, leafWeight keep117127 p = (∏ p ∈ M, leafWeight keep117127 p) * ∏ p ∈ Z, leafWeight keep117127 p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight keep117127)
  have hconvert : ∏ p ∈ L, weight keep117127 p = ∏ p ∈ L, leafWeight keep117127 p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight keep117127 p ≤ leafCap keep117127 := by
    rw [hconvert, hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (by cases keep117127 <;> decide +kernel)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ (binaryCut keep117127) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ (elevenCut keep117127) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ (binaryCut keep117127)) * (1 + 1 / (11 : ℚ) ^ (elevenCut keep117127)) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds keep117127 (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two keep117127)

/-- The balance forces an additional simple prime below 131071 in
the branch with 1783 present and 240283 absent. -/
theorem impossible_of_large_minimum {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P)
    (hMin : ∀ p ∈ P, p ∉ core → 131071 ≤ p) : False :=
  exclude_case false hP E hm he hm4 he4 hC h240283 hMin (by intro h; contradiction)

/-- If 117127 is the least additional simple prime in this branch, the balance
forces 131071. The successors of the enlarged core give seed exponents at
least 38 and 10. -/
theorem required_131071_of_117127_minimum {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h240283 : 240283 ∉ P) (h117127 : 117127 ∈ P)
    (hMin : ∀ p ∈ P, p ∉ core → 117127 ≤ p) : 131071 ∈ P := by
  by_contra hno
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
  exact exclude_case true hP E hm38 he10 hm4 he4 hC h240283 hMin (fun _ => hno)

end OMA.Erdos1052Z11Exclude131071Minimum
