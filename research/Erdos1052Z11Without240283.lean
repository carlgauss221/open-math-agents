import Erdos1052Z11Branch223Support
import Erdos1052Z11FineLeavesFirstLayer
import Erdos1052Z11ExcludeOnly524287
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Without240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B B_anti two_mul_le two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)
open OMA.Erdos1052Z11Branch223Sieve (branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11FineLeavesFirstLayer (fineRemainder)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def core : Finset ℕ := {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1783, 1933}

private def W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_one (p : ℕ) : 1 ≤ W p := by
  unfold W
  exact le_add_of_nonneg_right (by positivity)

private def sourceCut (tight : Bool) (c : ℕ) : ℕ := if tight then 260000 else 2 * c - 1

private def weight (tight : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * (W 1783 * B (sourceCut tight 1783)))
  else if p = 223 then W 223 * (W 1783 * B (sourceCut tight 1783))
  else if p = 1783 then W 1783 * B (sourceCut tight 1783)
  else if p = 43 then W 43 * B (sourceCut tight 43)
  else if p = 127 then W 127 * B 452881
  else if p = 241 then W 241 * B (sourceCut tight 241)
  else if p = 967 then W 967 * (W 1933 * B (sourceCut tight 1933))
  else if p = 1933 then W 1933 * B (sourceCut tight 1933)
  else B p

private theorem weight_bounds (tight : Bool) {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight tight p ∧ weight tight p ≤ B p := by
  by_cases hc3 : p = 3
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc5 : p = 5
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc31 : p = 31
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc61 : p = 61
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc7 : p = 7
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc223 : p = 223
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc1783 : p = 1783
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc43 : p = 43
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc127 : p = 127
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc241 : p = 241
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc967 : p = 967
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  by_cases hc1933 : p = 1933
  · subst p
    cases tight <;> norm_num [weight, sourceCut, W, B]
  have hw : weight tight p = B p := by
    simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, if_false]
  rw [hw]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {tight : Bool} {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight tight c) : W c * weight tight p ≤ weight tight c := by
  have hp' := (weight_bounds tight (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def omitted (tight : Bool) : Finset ℕ :=
  if tight then {8191, 131071, 5323, 117127} else {43}

private def leafWeight (tight : Bool) (p : ℕ) : ℚ :=
  if p ∈ omitted tight then 1 else weight tight p

private theorem leafWeight_one (tight : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight tight p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds tight hp).1

private theorem exclude_by_abundance (tight : Bool) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h223 : 223 ∈ P) (h1783 : 1783 ∈ P) (h1933 : 1933 ∈ P) (h240283 : 240283 ∉ P)
    (h43 : tight = false → 43 ∉ P)
    (hExtra : tight = true → ∀ p ∈ P, p ∉ core → 260000 ≤ p) : False := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, F7, F8⟩ := facts hP hK E
  obtain ⟨_, h5, _, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h61 := F7 61 (by decide) (by decide) (by decide) h61d
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hNotCoreSource : ∀ c ∈ ({43, 241, 1783, 1933} : Finset ℕ), ∀ p ∈ core,
      ¬ c ∣ p + 1 := by decide
  have sourceCut_le (c p : ℕ) (hc : c ∈ P) (hp : p ∈ P) (hd : c ∣ p + 1)
      (hset : c ∈ ({43, 241, 1783, 1933} : Finset ℕ)) : sourceCut tight c ≤ p := by
    cases tight
    · have hlo := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
      simp only [sourceCut, Bool.false_eq_true, if_false]
      omega
    · exact hExtra rfl p hp (fun hCore => hNotCoreSource c hset p hCore hd)
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight tight c ≠ B c → W c * weight tight p ≤ weight tight c := by
    intro p hp c hc hd _ hne
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      cases tight <;> norm_num [W, B, weight]
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
      subst p
      cases tight <;> norm_num [W, B, weight]
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      cases tight <;> norm_num [weight, sourceCut, W, B]
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 h1783 hd (by decide)
      subst p
      cases tight <;> norm_num [weight, sourceCut, W, B]
    by_cases hc1783 : c = 1783
    · subst c
      exact far (by cases tight <;> decide) (sourceCut_le 1783 p hc hp hd (by decide))
        (by cases tight <;> norm_num [weight, sourceCut])
    by_cases hc43 : c = 43
    · subst c
      exact far (by cases tight <;> decide) (sourceCut_le 43 p hc hp hd (by decide))
        (by cases tight <;> norm_num [weight, sourceCut])
    by_cases hc127 : c = 127
    · subst c
      have hs := (branch223_cutoffs_of_balance hP hm4 he4 h223 E).2 p hp hd
      have hlo := hs.resolve_left (fun eq => h240283 (eq ▸ hp))
      exact far (by decide) hlo (by cases tight <;> norm_num [weight])
    by_cases hc241 : c = 241
    · subst c
      exact far (by cases tight <;> decide) (sourceCut_le 241 p hc hp hd (by decide))
        (by cases tight <;> norm_num [weight, sourceCut])
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      cases tight <;> norm_num [weight, sourceCut, W, B]
    by_cases hc1933 : c = 1933
    · subst c
      exact far (by cases tight <;> decide) (sourceCut_le 1933 p hc hp hd (by decide))
        (by cases tight <;> norm_num [weight, sourceCut])
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127,
      hc241, hc967, hc1933, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight tight)
      (fun p hp => weight_bounds tight (hP p hp).1.two_le) hstep
  have hnoOmitted (p : ℕ) (hp : p ∈ P) : p ∉ omitted tight := by
    cases tight
    · simpa only [omitted, Bool.false_eq_true, if_false, Finset.mem_singleton] using
        (show p ≠ 43 from fun eq => h43 rfl (eq ▸ hp))
    · intro hmem
      have good : p = 8191 ∨ p = 131071 ∨ p = 5323 ∨ p = 117127 := by
        simpa [omitted] using hmem
      rcases good with rfl | rfl | rfl | rfl <;>
        exact (by decide : ¬ 260000 ≤ _) (hExtra rfl _ hp (by decide))
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight tight p = weight tight p := by
    simp only [leafWeight, if_neg (hnoOmitted p (hLP hp))]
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
  have hZ := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product (leafWeight tight) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one tight (by decide)) (leafWeight_one tight (by decide))
    (leafWeight_one tight (by decide)) (leafWeight_one tight (by decide))
    (leafWeight_one tight (by decide)) (leafWeight_one tight (by decide))
  have hsplit : ∏ p ∈ L, leafWeight tight p =
      (∏ p ∈ M, leafWeight tight p) * ∏ p ∈ Z, leafWeight tight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight tight)
  have hconvert : ∏ p ∈ L, weight tight p = ∏ p ∈ L, leafWeight tight p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  let β := leafWeight tight
  let C : ℚ := ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
      (1073741824 / 1073741822)) *
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)
  have htot : ∏ p ∈ L, weight tight p ≤ C := by
    rw [hconvert, hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (by cases tight <;> decide +kernel)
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
      (weight_bounds tight (hLp p hp).1.two_le).1)) (by positivity)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) * C < 2 := by
    cases tight <;> decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- The branch with 1783 present and 240283 absent contains 43 and a simple
prime outside its resulting core below 260000. -/
theorem required_core_addition_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm14 : 14 ≤ m) (he6 : 6 ≤ e)
    (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (h127 : 127 ∈ P) (h223 : 223 ∈ P) (h241 : 241 ∈ P)
    (h1783 : 1783 ∈ P) (h1933 : 1933 ∈ P) (h240283 : 240283 ∉ P) :
    core ⊆ P ∧ ∃ p ∈ P, p ∉ core ∧ p < 260000 := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3, h5, _, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have hm22 : 22 ≤ m := by
    by_contra! hsmall
    have hm18 : m = 18 := by omega
    exact h13 (F2 13 (by decide) (by decide) (by decide) (hm18.symm ▸ (by decide : 13 ∣ 2 ^ 18 + 1)))
  have h43 : 43 ∈ P := by
    by_contra hn
    exact exclude_by_abundance false hP E hm22 he6 hm4 he4 h223 h1783 h1933 h240283
      (fun _ => hn) (by intro h; contradiction)
  have h61 := F7 61 (by decide) (by decide) (by decide) (sixty_one_dvd_eleven_pow_add_one he4)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223 (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
    · exact h43
    · exact h61
    · exact h127
    · exact h223
    · exact h241
    · exact F1 967 (by decide) (by decide) (by decide) 1933 h1933 (by decide)
    · exact h1783
    · exact h1933
  · by_contra hn
    apply exclude_by_abundance true hP E hm22 he6 hm4 he4 h223 h1783 h1933 h240283
      (by intro h; contradiction)
    intro _ p hp hout
    exact le_of_not_gt (fun hsmall => hn ⟨p, hp, hout, hsmall⟩)

/-- Every additional simple prime is at least 22890 after the 12 core
primes are known. This excludes 5503, 8191, and 5323 in this branch. -/
theorem additional_ge_22890_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) : 22890 ≤ p := by
  by_contra! hSmall
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hC)
  rw [Finset.prod_insert hout]
  have hpPos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hP p hp).1.pos
  have hpLe : (p : ℚ) ≤ 22889 := by exact_mod_cast (show p ≤ 22889 by omega)
  have hcrit : (2 : ℚ) ≤ W 22889 * ∏ q ∈ core, W q := by decide +kernel
  have hW : W 22889 ≤ W p := by
    unfold W
    exact add_le_add_right (one_div_le_one_div_of_le hpPos hpLe) 1
  exact hcrit.trans (mul_le_mul_of_nonneg_right hW
    (Finset.prod_nonneg fun q _ => zero_le_one.trans (weight_one q)))

end OMA.Erdos1052Z11Without240283
