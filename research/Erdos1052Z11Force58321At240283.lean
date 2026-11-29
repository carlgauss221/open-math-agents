import Erdos1052Z11Sources1783And1933At240283
import Erdos1052Z11Force58321With862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Force58321At240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one B_anti fiber_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11FineLeaves (fineRemainder)
open OMA.Erdos1052Z11ValuationWith240283 (core valuation_ge_94_of_balance)
open OMA.Erdos1052Z11After1783And240283 (additional_prime_of_balance)
open OMA.Erdos1052Z11Sources1783And1933At240283 (source_1783_of_balance source_1933_of_balance)
open OMA.Erdos1052Z11AssignedSource241 (source241_assigned_ge)
open private sixty_one_dvd_seed from Erdos1052Z11Source117127At240283
open OMA.Erdos1052Z11Source117127At240283 (source_117127_cases_of_balance)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd)
open private smallMersenne mersenne_exp_ge_17 from Erdos1052Z11At166237Bounds
open private split_product from Erdos1052Z11FineLeaves
open private assigned131071_ge from Erdos1052Z11Force58321With862117

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

private def W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def baseWeight (p : ℕ) : ℚ :=
  if p = 3 then W 3 * W 5
  else if p = 5 then W 5
  else if p = 31 then W 31 * W 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * (W 1783 * B 228223))
  else if p = 223 then W 223 * (W 1783 * B 228223)
  else if p = 1783 then W 1783 * B 228223
  else if p = 43 then W 43 * (W 240283 * B 1441697)
  else if p = 240283 then W 240283 * B 1441697
  else if p = 127 then W 127
  else if p = 241 then W 241 * B 493567
  else if p = 967 then W 967 * (W 1933 * B 3726823)
  else if p = 1933 then W 1933 * B 3726823
  else if p = 117127 then W 117127 * B 82457407
  else if p = 131071 then W 131071 * B 4194271
  else B p

private theorem baseWeight_bounds {p : ℕ} (hp : 2 ≤ p) : W p ≤ baseWeight p ∧ baseWeight p ≤ B p := by
  by_cases heq3 : p = 3
  · subst p
    decide +kernel
  by_cases heq5 : p = 5
  · subst p
    decide +kernel
  by_cases heq31 : p = 31
  · subst p
    decide +kernel
  by_cases heq61 : p = 61
  · subst p
    decide +kernel
  by_cases heq7 : p = 7
  · subst p
    decide +kernel
  by_cases heq223 : p = 223
  · subst p
    decide +kernel
  by_cases heq1783 : p = 1783
  · subst p
    decide +kernel
  by_cases heq43 : p = 43
  · subst p
    decide +kernel
  by_cases heq240283 : p = 240283
  · subst p
    decide +kernel
  by_cases heq127 : p = 127
  · subst p
    decide +kernel
  by_cases heq241 : p = 241
  · subst p
    decide +kernel
  by_cases heq967 : p = 967
  · subst p
    decide +kernel
  by_cases heq1933 : p = 1933
  · subst p
    decide +kernel
  by_cases heq117127 : p = 117127
  · subst p
    decide +kernel
  by_cases heq131071 : p = 131071
  · subst p
    decide +kernel
  rw [show baseWeight p = B p by
    simp only [baseWeight, heq3, heq5, heq31, heq61, heq7, heq223, heq1783, heq43, heq240283, heq127, heq241, heq967, heq1933, heq117127, heq131071, if_false]]
  exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hp, le_rfl⟩

private def weight (p : ℕ) : ℚ :=
  if p = 8191 ∨ p = 5323 then 1 else baseWeight p

private theorem weight_one (p : ℕ) (hp : 2 ≤ p) : 1 ≤ weight p := by
  unfold weight
  split
  · exact le_rfl
  · exact (le_add_of_nonneg_right (by positivity) : 1 ≤ W p).trans (baseWeight_bounds hp).1

private theorem source240283_ge {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 240283 ∣ p + 1) : 1441697 ≤ p := by
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide : Nat.Coprime 2 240283) hd
  change p + 1 = 480566 * k at hk
  have hk0 : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have small (j : ℕ) (hj0 : 0 < j) (hj3 : j < 3) : j = 1 ∨ j = 2 := by omega
  have hk3 : 3 ≤ k := by
    by_contra! h
    rcases small k hk0 h with rfl | rfl
    · have eq : p = 480565 := Nat.succ.inj hk
      exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 480565) (by decide) (by decide) (eq ▸ hp)
    · have eq : p = 961131 := Nat.succ.inj hk
      exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 961131) (by decide) (by decide) (eq ▸ hp)
  have h := Nat.mul_le_mul_left 480566 hk3
  rw [← hk] at h
  exact Nat.le_of_succ_le_succ h

/-- Treat 131071 and 524287 individually, and bound the rest from exponent 24. -/
private theorem mersenne_product_after524287 (β : ℕ → ℚ) {L : Finset ℕ}
    (hLp : ∀ p ∈ L, p.Prime) (hform : ∀ p ∈ L, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ B p)
    (hβ1 : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p) :
    ∏ p ∈ L, β p ≤ (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) * (8388608 / 8388606) := by
  classical
  let D := insert 524287 (insert 131071 smallMersenne)
  have hD : ∀ p ∈ D, 1 ≤ β p := by
    intro p hp
    simp only [D, smallMersenne, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hβ1 _ (by decide)
  have htail : ∏ p ∈ L.filter (fun p => p ∉ D), B p ≤ (8388608 : ℚ) / 8388606 := by
    have h := fiber_bound (u := 8388608) (by decide) (L.filter (fun p => p ∉ D)) (fun p hp => by
      obtain ⟨hpL, hpD⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := hform p hpL
      have h17 := mersenne_exp_ge_17 (hLp p hpL) hk
        (fun h => hpD (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
      have h24 : 24 ≤ k := by
        by_contra! hlt
        interval_cases k
        · have eq : p = 131071 := Nat.succ.inj hk
          exact hpD (eq.symm ▸ (by decide : 131071 ∈ D))
        · have eq : p = 262143 := Nat.succ.inj hk
          exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 262143) (by decide) (by decide)
            (eq ▸ hLp p hpL)
        · have eq : p = 524287 := Nat.succ.inj hk
          exact hpD (eq.symm ▸ (by decide : 524287 ∈ D))
        · have eq : p = 1048575 := Nat.succ.inj hk
          exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048575) (by decide) (by decide)
            (eq ▸ hLp p hpL)
        · have eq : p = 2097151 := Nat.succ.inj hk
          exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2097151) (by decide) (by decide)
            (eq ▸ hLp p hpL)
        · have eq : p = 4194303 := Nat.succ.inj hk
          exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4194303) (by decide) (by decide)
            (eq ▸ hLp p hpL)
        · have eq : p = 8388607 := Nat.succ.inj hk
          exact Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 8388607) (by decide) (by decide)
            (eq ▸ hLp p hpL)
      have h23 : 23 < k := lt_of_lt_of_le (by decide : 23 < 24) h24
      refine ⟨k - 23, Nat.sub_pos_of_lt h23, ?_⟩
      rw [show 8388608 = 2 ^ 23 by decide, ← pow_add, Nat.sub_add_cancel h23.le]
      exact hk)
    simpa [B, show (8388608 : ℚ) - 2 = 8388606 by norm_num] using h
  have h := split_product β (T := L) (D := D) hβ hD
  have hb := h.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))
  have hd : (∏ p ∈ D, β p) = β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287 := by
    unfold D smallMersenne
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  simpa only [hd] using hb

private theorem far {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ baseWeight c) : W c * baseWeight p ≤ baseWeight c :=
  (mul_le_mul_of_nonneg_left ((baseWeight_bounds (hN.trans hp)).2.trans (B_anti hN hp))
    (by unfold W; positivity)).trans hcap

private theorem exclude_without_58321 {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h58321 : 58321 ∉ P) : False := by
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
  have hweight {p : ℕ} (hp : p ∈ P) : weight p = baseWeight p := by
    have neq (q : ℕ) (hq : q ∉ P) : p ≠ q := fun heq => hq (heq ▸ hp)
    simp only [weight, neq _ no8191, neq _ no5323, or_false, if_false]
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c hcP hd hmin hne
    rw [hweight hcP] at hne
    rw [hweight hcP, hweight hp]
    have mins (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (Finset.notMem_singleton.mpr hq11) hqd
    by_cases heq3 : c = 3
    · subst c
      have eq := h3source p hp hd
      subst p
      decide +kernel
    by_cases heq5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases heq31 : c = 31
    · subst c
      have eq := F3 31 (hP _ hcP).1 (by decide) (by decide) p hp 61 (hC (by decide)) hd (by decide)
      subst p
      decide +kernel
    by_cases heq61 : c = 61
    · subst c
      exact (F8 61 (hP _ hcP).1 (by decide) (by decide) h61d p hp hd).elim
    by_cases heq7 : c = 7
    · subst c
      have eq := F3 7 (hP _ hcP).1 (by decide) (by decide) p hp 223 (hC (by decide)) hd (by decide)
      subst p
      decide +kernel
    by_cases heq223 : c = 223
    · subst c
      have eq := F3 223 (hP _ hcP).1 (by decide) (by decide) p hp 1783 (hC (by decide)) hd (by decide)
      subst p
      decide +kernel
    by_cases heq1783 : c = 1783
    · subst c
      apply far (N := 228223) (by decide) ?_ (by decide +kernel)
      rcases source_1783_of_balance hP E hm4 he4 hC hp hd with
        rfl | rfl | rfl | rfl | rfl | rfl | hb
      all_goals first | exact (by decide : 228223 ≤ 813843217).trans hb | decide
    by_cases heq43 : c = 43
    · subst c
      have eq := F3 43 (hP _ hcP).1 (by decide) (by decide) p hp 240283 (hC (by decide)) hd (by decide)
      subst p
      decide +kernel
    by_cases heq240283 : c = 240283
    · subst c
      apply far (N := 1441697) (by decide) ?_ (by decide +kernel)
      exact source240283_ge (hP p hp).1 (hP p hp).2 hd
    by_cases heq127 : c = 127
    · subst c
      have eq := F3 127 (hP _ hcP).1 (by decide) (by decide) p hp 240283 (hC (by decide)) hd (by decide)
      subst p
      exact ((by decide : ¬ 127 ≤ 43) (mins 43 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases heq241 : c = 241
    · subst c
      exact far (N := 493567) (by decide)
        (source241_assigned_ge hP hm4 he4 (hC (by decide)) E h58321 hp hd mins) (by decide +kernel)
    by_cases heq967 : c = 967
    · subst c
      have eq := F3 967 (hP _ hcP).1 (by decide) (by decide) p hp 1933 (hC (by decide)) hd (by decide)
      subst p
      decide +kernel
    by_cases heq1933 : c = 1933
    · subst c
      apply far (N := 3726823) (by decide) ?_ (by decide +kernel)
      rcases source_1933_of_balance hP E hm4 he4 hC hp hd with
        rfl | rfl | rfl | rfl | rfl | hb
      all_goals first | exact (by decide : 3726823 ≤ 882310117).trans hb | decide
    by_cases heq117127 : c = 117127
    · subst c
      apply far (N := 82457407) (by decide) ?_ (by decide +kernel)
      rcases source_117127_cases_of_balance hP E hm4 he4 hC hp hd with rfl | rfl | rfl | hb
      all_goals first | exact (by decide : 82457407 ≤ 5926626199).trans hb | decide
    by_cases heq131071 : c = 131071
    · subst c
      exact far (N := 4194271) (by decide)
        (assigned131071_ge (hP p hp).1 (hP p hp).2 hd mins) (by decide +kernel)
    exact (hne (by
      simp only [baseWeight, heq3, heq5, heq31, heq61, heq7, heq223, heq1783, heq43, heq240283, heq127, heq241, heq967, heq1933, heq117127, heq131071, if_false])).elim
  have hB : ∀ q ∈ P, W q ≤ weight q ∧ weight q ≤ B q := by
    intro q hq
    rw [hweight hq]
    exact baseWeight_bounds (hP q hq).1.two_le
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E weight hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ weight p ∧ weight p ≤ B p :=
    ⟨weight_one p (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product_after524287 weight (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have heq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (heq ▸ hqd))) (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    weight_one
  have hZ := OMA.Erdos1052Z11FineLeaves.leaf_product weight (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hD p (Finset.mem_filter.mp hp).1)
    (weight_one 43 (by decide)) (weight_one 241 (by decide)) (weight_one 967 (by decide))
    (weight_one 5323 (by decide)) (weight_one 117127 (by decide)) (weight_one 10307263 (by decide))
  have hsplit : ∏ p ∈ L, weight p = (∏ p ∈ M, weight p) * ∏ p ∈ Z, weight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) weight
  let C : ℚ := ((weight 3 * weight 7 * weight 31 * weight 127 * weight 8191 * weight 131071 * weight 524287) * (8388608 / 8388606)) *
      ((weight 43 * weight 241 * weight 967 * weight 5323 * weight 117127 * weight 10307263) * fineRemainder)
  have hMpos : 0 ≤ (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191 * weight 131071 * weight 524287) * (8388608 / 8388606) := by
    have h3 : 0 ≤ weight 3 := zero_le_one.trans (weight_one 3 (by decide))
    have h7 : 0 ≤ weight 7 := zero_le_one.trans (weight_one 7 (by decide))
    have h31 : 0 ≤ weight 31 := zero_le_one.trans (weight_one 31 (by decide))
    have h127 : 0 ≤ weight 127 := zero_le_one.trans (weight_one 127 (by decide))
    have h8191 : 0 ≤ weight 8191 := zero_le_one.trans (weight_one 8191 (by decide))
    have h131071 : 0 ≤ weight 131071 := zero_le_one.trans (weight_one 131071 (by decide))
    have h524287 : 0 ≤ weight 524287 := zero_le_one.trans (weight_one 524287 (by decide))
    positivity
  have htot : ∏ p ∈ L, weight p ≤ C := by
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
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp).1) (by positivity)
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (1 + 1 / (11 : ℚ) ^ 6) * C < 2 := by
    dsimp only [C]
    decide +kernel
  exact (not_lt_of_ge (hmain.trans hcap)) hnum

/-- The balance with 1783 and 240283 requires 58321. -/
theorem required_of_balance {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 22 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) : 58321 ∈ P := by
  by_contra hno
  exact exclude_without_58321 hP E hm he hm4 he4 hC hno

/-- In the branch of H1 with 1783 and 240283 present, 58321 divides n. -/
theorem required {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm4 : padicValNat 2 n % 4 = 2) (hm20 : padicValNat 2 n % 20 ≠ 10)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h967 : 967 ∣ n) (h1783 : 1783 ∣ n)
    (h1933 : 1933 ∣ n) (h240283 : 240283 ∣ n) :
    58321 ∣ n := by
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
  exact dvd (required_of_balance hP E ((by decide : 22 ≤ 94).trans hm94) he6 hm4 he4 hC)

end OMA.Erdos1052Z11Force58321At240283
