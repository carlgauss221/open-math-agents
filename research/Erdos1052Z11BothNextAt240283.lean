import Erdos1052Z11BothWithout228223At240283
import Erdos1052Z11AssignedSourcesAt240283
import Erdos1052Z11FineLeavesExtended
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11BothNextAt240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11FineLeavesExtended (fineRemainder)
open OMA.Erdos1052Z11ValuationWith240283 (core valuation_ge_94_of_balance)
open OMA.Erdos1052Z11After1783And240283 (additional_prime_of_balance)
open OMA.Erdos1052Z11Sources1783And1933At240283 (source_1783_of_balance source_1933_ge_with_58321)
open private sixty_one_dvd_seed from Erdos1052Z11Source117127At240283
open OMA.Erdos1052Z11Source117127At240283 (source_117127_cases_of_balance)
open OMA.Erdos1052Z11NextAt240283 (source58321_ge)
open OMA.Erdos1052Z11AssignedSourcesAt240283 (assigned_source_58321 assigned_source_240283)
open private assigned131071_ge from Erdos1052Z11Force58321With862117
open private mersenne_product_after524287 from Erdos1052Z11Force58321At240283

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

private def W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def baseWeight (keep524 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then W 3 * W 5
  else if p = 5 then W 5
  else if p = 31 then W 31 * W 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * (W 1783 * B 27615103))
  else if p = 223 then W 223 * (W 1783 * B 27615103)
  else if p = 1783 then W 1783 * B 27615103
  else if p = 43 then W 43 * (W 240283 * B 10572451)
  else if p = 240283 then W 240283 * B 10572451
  else if p = 127 then W 127
  else if p = 241 then W 241 * (W 58321 * B (if keep524 then 29860351 else 466567))
  else if p = 967 then W 967 * (W 1933 * B 29938303)
  else if p = 1933 then W 1933 * B 29938303
  else if p = 58321 then W 58321 * B (if keep524 then 29860351 else 466567)
  else if p = 117127 then W 117127 * B 82457407
  else if p = 131071 then W 131071 * B 4194271
  else B p

private theorem baseWeight_bounds (keep524 : Bool) {p : ℕ} (hp : 2 ≤ p) : W p ≤ baseWeight keep524 p ∧ baseWeight keep524 p ≤ B p := by
  by_cases heq3 : p = 3
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq5 : p = 5
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq31 : p = 31
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq61 : p = 61
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq7 : p = 7
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq223 : p = 223
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq1783 : p = 1783
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq43 : p = 43
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq240283 : p = 240283
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq127 : p = 127
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq241 : p = 241
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq967 : p = 967
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq1933 : p = 1933
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq58321 : p = 58321
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq117127 : p = 117127
  · subst p
    cases keep524 <;> decide +kernel
  by_cases heq131071 : p = 131071
  · subst p
    cases keep524 <;> decide +kernel
  rw [show baseWeight keep524 p = B p by
    simp only [baseWeight, heq3, heq5, heq31, heq61, heq7, heq223, heq1783, heq43, heq240283, heq127, heq241, heq967, heq1933, heq58321, heq117127, heq131071, if_false]]
  exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hp, le_rfl⟩

private def weight (keep524 : Bool) (p : ℕ) : ℚ :=
  if p = 8191 ∨ p = 5323 ∨ (keep524 = false ∧ p = 524287)
  then 1 else baseWeight keep524 p

private theorem weight_one (keep524 : Bool) (p : ℕ) (hp : 2 ≤ p) : 1 ≤ weight keep524 p := by
  unfold weight
  split
  · exact le_rfl
  · exact (le_add_of_nonneg_right (by positivity) : 1 ≤ W p).trans (baseWeight_bounds keep524 hp).1

private theorem far (keep524 : Bool) {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ baseWeight keep524 c) : W c * baseWeight keep524 p ≤ baseWeight keep524 c :=
  (mul_le_mul_of_nonneg_left ((baseWeight_bounds keep524 (hN.trans hp)).2.trans (B_anti hN hp))
    (by unfold W; positivity)).trans hcap

/-- In the absence of the prime 13, e ≡ 2 mod 4 and e ≥ 6 imply e ≥ 10. -/
theorem exponent_ge_10_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (he6 : 6 ≤ e) (he4 : e % 4 = 2) (h13 : 13 ∉ P) : 10 ≤ e := by
  by_contra! hlt
  have eq : e = 6 := by omega
  subst e
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ 6 → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  have hseed := (facts hP hK E).2.2.2.2.2.2.1
  exact h13 (hseed 13 (by decide) (by decide) (by decide) (by decide))

private theorem exclude_one_missing {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 10 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h58321 : 58321 ∈ P) (h228223 : 228223 ∉ P) (keep524 : Bool)
    (absent524 : keep524 = false → 524287 ∉ P) (absent466 : keep524 = true → 466567 ∉ P) :
    False := by
  let β := weight keep524
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP hz (by decide) E hm4
  have h61d := sixty_one_dvd_seed he4
  have no8191 : 8191 ∉ P := by
    intro hp
    have h := additional_prime_of_balance hP E hm4 he4 hC 8191 hp (by decide) (by decide)
    norm_num at h
  have no5323 : 5323 ∉ P := by
    intro hp
    have h := additional_prime_of_balance hP E hm4 he4 hC 5323 hp (by decide) (by decide)
    norm_num at h
  have hweight {p : ℕ} (hp : p ∈ P) : β p = baseWeight keep524 p := by
    have neq (q : ℕ) (hq : q ∉ P) : p ≠ q := fun heq => hq (heq ▸ hp)
    have no524 : ¬ (keep524 = false ∧ p = 524287) :=
      fun ⟨hb, eq⟩ => neq _ (absent524 hb) eq
    simp only [β, weight, neq _ no8191, neq _ no5323, no524, or_false, if_false]
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ B c → W c * β p ≤ β c := by
    intro p hp c hcP hd hmin hne
    rw [hweight hcP] at hne
    rw [hweight hcP, hweight hp]
    have mins (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (Finset.notMem_singleton.mpr hq11) hqd
    by_cases heq3 : c = 3
    · subst c
      have eq := h3source p hp hd
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases heq31 : c = 31
    · subst c
      have eq := F3 31 (hP _ hcP).1 (by decide) (by decide) p hp 61 (hC (by decide)) hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq61 : c = 61
    · subst c
      exact (F8 61 (hP _ hcP).1 (by decide) (by decide) h61d p hp hd).elim
    by_cases heq7 : c = 7
    · subst c
      have eq := F3 7 (hP _ hcP).1 (by decide) (by decide) p hp 223 (hC (by decide)) hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq223 : c = 223
    · subst c
      have eq := F3 223 (hP _ hcP).1 (by decide) (by decide) p hp 1783 (hC (by decide)) hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq1783 : c = 1783
    · subst c
      apply far keep524 (N := 27615103) (by decide) ?_ (by cases keep524 <;> decide +kernel)
      rcases source_1783_of_balance hP E hm4 he4 hC hp hd with
        rfl | rfl | rfl | rfl | rfl | rfl | hb
      · exact (h228223 hp).elim
      all_goals first | exact (by decide : 27615103 ≤ 813843217).trans hb | decide
    by_cases heq43 : c = 43
    · subst c
      have eq := F3 43 (hP _ hcP).1 (by decide) (by decide) p hp 240283 (hC (by decide)) hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq240283 : c = 240283
    · subst c
      apply far keep524 (N := 10572451) (by decide) ?_ (by cases keep524 <;> decide +kernel)
      exact assigned_source_240283 (hP p hp).1 (hP p hp).2 hd mins
    by_cases heq127 : c = 127
    · subst c
      have eq := F3 127 (hP _ hcP).1 (by decide) (by decide) p hp 240283 (hC (by decide)) hd (by decide)
      subst p
      exact ((by decide : ¬ 127 ≤ 43) (mins 43 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases heq241 : c = 241
    · subst c
      have eq := F3 241 (hP _ hcP).1 (by decide) (by decide) p hp 58321 h58321 hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq967 : c = 967
    · subst c
      have eq := F3 967 (hP _ hcP).1 (by decide) (by decide) p hp 1933 (hC (by decide)) hd (by decide)
      subst p
      cases keep524 <;> decide +kernel
    by_cases heq1933 : c = 1933
    · subst c
      exact far keep524 (N := 29938303) (by decide)
        (source_1933_ge_with_58321 hP E hm4 he4 hC h58321 hp hd) (by cases keep524 <;> decide +kernel)
    by_cases heq58321 : c = 58321
    · subst c
      cases hkeep : keep524
      · exact far false (N := 466567) (by decide) (source58321_ge (hP p hp).1 (hP p hp).2 hd)
          (by decide +kernel)
      · apply far true (N := 29860351) (by decide) ?_ (by decide +kernel)
        rcases assigned_source_58321 (hP p hp).1 (hP p hp).2 hd mins with rfl | hb
        · exact (absent466 hkeep hp).elim
        · exact hb
    by_cases heq117127 : c = 117127
    · subst c
      apply far keep524 (N := 82457407) (by decide) ?_ (by cases keep524 <;> decide +kernel)
      rcases source_117127_cases_of_balance hP E hm4 he4 hC hp hd with rfl | rfl | rfl | hb
      all_goals first | exact (by decide : 82457407 ≤ 5926626199).trans hb | decide
    by_cases heq131071 : c = 131071
    · subst c
      exact far keep524 (N := 4194271) (by decide)
        (assigned131071_ge (hP p hp).1 (hP p hp).2 hd mins) (by cases keep524 <;> decide +kernel)
    exact (hne (by
      simp only [baseWeight, heq3, heq5, heq31, heq61, heq7, heq223, heq1783, heq43, heq240283, heq127, heq241, heq967, heq1933, heq58321, heq117127, heq131071, if_false])).elim
  have hB : ∀ q ∈ P, W q ≤ β q ∧ β q ≤ B q := by
    intro q hq
    rw [hweight hq]
    exact baseWeight_bounds keep524 (hP q hq).1.two_le
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E β hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ β p ∧ β p ≤ B p :=
    ⟨(weight_one keep524) p (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product_after524287 β (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd))) (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one keep524)
  have hZ := OMA.Erdos1052Z11FineLeavesExtended.leaf_product β (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    ((weight_one keep524) 43 (by decide)) ((weight_one keep524) 241 (by decide)) ((weight_one keep524) 967 (by decide))
    ((weight_one keep524) 5323 (by decide)) ((weight_one keep524) 117127 (by decide)) ((weight_one keep524) 10307263 (by decide))
  have hsplit : ∏ p ∈ L, β p = (∏ p ∈ M, β p) * ∏ p ∈ Z, β p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) β
  let C : ℚ := ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) * (8388608 / 8388606)) *
      ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)
  have hMpos : 0 ≤ (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) * (8388608 / 8388606) := by
    have h3 : 0 ≤ β 3 := zero_le_one.trans ((weight_one keep524) 3 (by decide))
    have h7 : 0 ≤ β 7 := zero_le_one.trans ((weight_one keep524) 7 (by decide))
    have h31 : 0 ≤ β 31 := zero_le_one.trans ((weight_one keep524) 31 (by decide))
    have h127 : 0 ≤ β 127 := zero_le_one.trans ((weight_one keep524) 127 (by decide))
    have h8191 : 0 ≤ β 8191 := zero_le_one.trans ((weight_one keep524) 8191 (by decide))
    have h131071 : 0 ≤ β 131071 := zero_le_one.trans ((weight_one keep524) 131071 (by decide))
    have h524287 : 0 ≤ β 524287 := zero_le_one.trans ((weight_one keep524) 524287 (by decide))
    positivity
  have htot : ∏ p ∈ L, β p ≤ C := by
    rw [hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p (Finset.mem_filter.mp hp).1).1) hMpos
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 22 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp).1) (by positivity)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 10) * C < 2 := by
    cases keep524 <;> dsimp only [C, β] <;> decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- Without 228223, the balance with 58321 forces both 466567 and 524287. -/
theorem both_next_required_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 10 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h58321 : 58321 ∈ P) (h228223 : 228223 ∉ P) :
    466567 ∈ P ∧ 524287 ∈ P := by
  constructor
  · by_contra h466
    exact exclude_one_missing hP E hm he hm4 he4 hC h58321 h228223
      true (fun hb => ((by decide : true ≠ false) hb).elim) (fun _ => h466)
  · by_contra h524
    exact exclude_one_missing hP E hm he hm4 he4 hC h58321 h228223
      false (fun _ => h524) (fun hb => ((by decide : false ≠ true) hb).elim)

/-- In H1, with 1783 and 240283 present and 228223 absent, both 466567 and 524287 divide n. -/
theorem both_next_required {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm4 : padicValNat 2 n % 4 = 2) (hm20 : padicValNat 2 n % 20 ≠ 10)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h967 : 967 ∣ n) (h1783 : 1783 ∣ n)
    (h1933 : 1933 ∣ n) (h240283 : 240283 ∣ n) (h228223 : ¬ 228223 ∣ n) :
    466567 ∣ n ∧ 524287 ∣ n := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 11)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP (by decide) (by decide) E hm4
  have h223P := hmem (by decide : Nat.Prime 223) (by decide) (by decide) h223
  have h240283P := hmem (by norm_num : Nat.Prime 240283) (by decide) (by decide) h240283
  have h61P := F7 61 (by decide) (by decide) (by decide) (sixty_one_dvd_seed he4)
  have hC : core ⊆ P := by
    intro q hq
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61P (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 240283 h240283P (by decide)
    · exact h61P
    · exact F1 127 (by decide) (by decide) (by decide) 240283 h240283P (by decide)
    · exact h223P
    · exact hmem (by decide) (by decide) (by decide) h241
    · exact hmem (by decide) (by decide) (by decide) h967
    · exact hmem (by decide) (by decide) (by decide) h1783
    · exact hmem (by decide) (by decide) (by decide) h1933
    · exact h240283P
  have dvd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
  have hm94 := valuation_ge_94_of_balance hP E hm4 hm20 hm28 (fun hp => h13 (dvd hp)) hC
  have hm22 := (by decide : 22 ≤ 94).trans hm94
  have h58321 := OMA.Erdos1052Z11Force58321At240283.required_of_balance hP E hm22 he6 hm4 he4 hC
  have he10 := exponent_ge_10_of_balance hP E he6 he4 (fun hp => h13 (dvd hp))
  obtain ⟨h466, h524⟩ := both_next_required_of_balance hP E hm22 he10 hm4 he4 hC h58321
    (fun hp => h228223 (dvd hp))
  exact ⟨dvd h466, dvd h524⟩

end OMA.Erdos1052Z11BothNextAt240283
