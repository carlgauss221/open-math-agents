import Erdos1052Z11ForceAt862117
import Erdos1052Z11AssignedSource241
import Erdos1052Z11Shared5503Source
import Erdos1052Z11UniqueSource862117
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Force58321With862117

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one one_add_le_B B_anti fiber_bound two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11At166237Bounds (twice_dvd three_assigned_source_bounds)
open OMA.Erdos1052Z11FineLeaves (fineRemainder)
open OMA.Erdos1052Z11Branch223Sieve (branch223_cutoffs_of_balance)
open OMA.Erdos1052Z11Shared5503Source (assigned_source5503_ge)
open OMA.Erdos1052Z11UniqueSource862117 (lower_bound)
open private prime862117 from Erdos1052Z11UniqueSource862117
open OMA.Erdos1052Z11AssignedSource241 (source241_assigned_ge)
open private smooth_under_22 smallMersenne mersenne_exp_ge_17 from Erdos1052Z11At166237Bounds
open private split_product from Erdos1052Z11FineLeaves

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

private def W (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem assigned131071_ge {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : 131071 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 131071 ≤ q) :
    4194271 ≤ p := by
  by_contra! hbound
  obtain ⟨k, hk⟩ := twice_dvd hp hp2 (by decide : Nat.Coprime 2 131071) hd
  change p + 1 = 262142 * k at hk
  have hklo : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  have hkhi : k < 16 := by
    by_contra! h
    have hge : 4194272 ≤ 262142 * k := Nat.mul_le_mul_left 262142 h
    rw [← hk] at hge
    exact (by decide : ¬ 4194272 ≤ 4194271) (hge.trans (Nat.succ_le_of_lt hbound))
  have hsupport (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqk : q ∣ k) : q = 11 := by
    by_contra hn
    have hqp : q ∣ p + 1 := hk.symm ▸ (hqk.trans (dvd_mul_left k 262142))
    exact (not_le_of_gt hkhi) ((by decide : 16 ≤ 131071).trans
      ((hmin q hq hq2 hn hqp).trans (Nat.le_of_dvd hklo hqk)))
  have hc := smooth_under_22 hklo (hkhi.trans (by decide)) hsupport
  have hp' : (262142 * k - 1).Prime := by simpa only [← hk, Nat.add_sub_cancel] using hp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hp'
  · norm_num at hp'
  · norm_num at hp'
  · norm_num at hp'
  · norm_num at hp'
  · exact (by decide : ¬ 16 < 16) hkhi

/-- Treat 131071 individually. The remaining Mersenne primes begin at exponent 19. -/
private theorem mersenne_product_after131071 (β : ℕ → ℚ) {L : Finset ℕ}
    (hLp : ∀ p ∈ L, p.Prime) (hform : ∀ p ∈ L, ∃ k, p + 1 = 2 ^ k)
    (hβ : ∀ p ∈ L, 1 ≤ β p ∧ β p ≤ B p)
    (hβ1 : ∀ p : ℕ, 2 ≤ p → 1 ≤ β p) :
    ∏ p ∈ L, β p ≤ (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071) * (262144 / 262142) := by
  classical
  let D := insert 131071 smallMersenne
  have hD : ∀ p ∈ D, 1 ≤ β p := by
    intro p hp
    simp only [D, smallMersenne, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hβ1 _ (by decide)
  have htail : ∏ p ∈ L.filter (fun p => p ∉ D), B p ≤ (262144 : ℚ) / 262142 := by
    have h := fiber_bound (u := 262144) (by decide) (L.filter (fun p => p ∉ D)) (fun p hp => by
      obtain ⟨hpL, hpD⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := hform p hpL
      have h17 := mersenne_exp_ge_17 (hLp p hpL) hk
        (fun h => hpD (Finset.mem_insert_of_mem h))
      have h19 : 19 ≤ k := by
        by_contra! hlt
        have cases : k = 17 ∨ k = 18 := by omega
        rcases cases with rfl | rfl
        · have eq : p = 131071 := by norm_num at hk; omega
          exact hpD (eq ▸ (Finset.mem_insert_self _ _))
        · have eq : p = 262143 := by norm_num at hk; omega
          exact (by norm_num : ¬ Nat.Prime 262143) (eq ▸ hLp p hpL)
      refine ⟨k - 18, by omega, ?_⟩
      rw [show 262144 = 2 ^ 18 by decide, ← pow_add, show k - 18 + 18 = k by omega]
      exact hk)
    simpa [B, show (262144 : ℚ) - 2 = 262142 by norm_num] using h
  have h := split_product β (T := L) (D := D) hβ hD
  have hb := h.trans (mul_le_mul_of_nonneg_left htail
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))
  have hd : (∏ p ∈ D, β p) = β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 := by
    unfold D smallMersenne
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  simpa only [hd] using hb

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * (W 862117 * B 27587743))
  else if p = 223 then W 223 * (W 862117 * B 27587743)
  else if p = 862117 then W 862117 * B 27587743
  else if p = 43 then W 43 * (W 5503 * B 3874111)
  else if p = 5503 then W 5503 * B 3874111
  else if p = 127 then W 127 * B 452881
  else if p = 241 then W 241 * B 493567
  else if p = 967 then W 967 * W 1933
  else if p = 1933 then W 1933
  else if p = 8191 then W 8191 * (W 16381 * B 720763)
  else if p = 16381 then W 16381 * B 720763
  else if p = 5323 then W 5323 * B 234211
  else if p = 117127 then W 117127 * B 5153587
  else if p = 131071 then W 131071 * B 4194271
  else B p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) : W p ≤ weight p ∧ weight p ≤ B p := by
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
  by_cases heq862117 : p = 862117
  · subst p
    decide +kernel
  by_cases heq43 : p = 43
  · subst p
    decide +kernel
  by_cases heq5503 : p = 5503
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
  by_cases heq8191 : p = 8191
  · subst p
    decide +kernel
  by_cases heq16381 : p = 16381
  · subst p
    decide +kernel
  by_cases heq5323 : p = 5323
  · subst p
    decide +kernel
  by_cases heq117127 : p = 117127
  · subst p
    decide +kernel
  by_cases heq131071 : p = 131071
  · subst p
    decide +kernel
  rw [show weight p = B p by simp only [weight, heq3, heq5, heq31, heq61, heq7, heq223, heq862117, heq43, heq5503, heq127, heq241, heq967, heq1933, heq8191, heq16381, heq5323, heq117127, heq131071, if_false]]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem weight_one (p : ℕ) (hp : 2 ≤ p) : 1 ≤ weight p :=
  (le_add_of_nonneg_right (by positivity) : 1 ≤ W p).trans (weight_bounds hp).1

private theorem far {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight c) : W c * weight p ≤ weight c :=
  (mul_le_mul_of_nonneg_left ((weight_bounds (hN.trans hp)).2.trans (B_anti hN hp))
    (by unfold W; positivity)).trans hcap

private theorem exclude_of_source241 {P : Finset ℕ} {m e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 14 ≤ m) (he : 6 ≤ e) (hm4 : m % 4 = 2) (hm28 : m % 28 ≠ 14) (he4 : e % 4 = 2) (h13 : 13 ∉ P)
    (h223 : 223 ∈ P) (h1933 : 1933 ∈ P) (h862117 : 862117 ∈ P)
    (h5503 : 5503 ∈ P) (h16381 : 16381 ∈ P)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (h241 : ∀ p ∈ P, 241 ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → 241 ≤ q) →
      493567 ≤ p) : False := by
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, F2, F3, F4, _, _, F7, F8⟩ := facts hP hK E
  obtain ⟨_, h5P, _, _⟩ := setup5 hP hz (by decide) E hm4
  have h61d : 61 ∣ 1 + 11 ^ e := by
    obtain ⟨j, rfl⟩ : ∃ j, e = 4 * j + 2 := ⟨e / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h61P := F7 61 (by decide) (by decide) (by decide) h61d
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hm22 : 22 ≤ m := by
    by_contra! hsmall
    have hm18 : m = 18 := by omega
    exact h13 (F2 13 (by decide) (by decide) (by decide) (hm18.symm ▸ (by decide +kernel : 13 ∣ 2 ^ 18 + 1)))
  have step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c hcP hd hmin hne
    have mins (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases heq3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
      subst p
      decide +kernel
    by_cases heq5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases heq31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      subst p
      decide +kernel
    by_cases heq61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases heq7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      decide +kernel
    by_cases heq223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      decide +kernel
    by_cases heq862117 : c = 862117
    · subst c
      exact far (N := 27587743) (by decide) (lower_bound (hP p hp).1 (hP p hp).2 hd) (by decide +kernel)
    by_cases heq43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 5503 h5503 hd (by decide)
      subst p
      decide +kernel
    by_cases heq5503 : c = 5503
    · subst c
      exact far (N := 3874111) (by decide)
        (assigned_source5503_ge hP hm4 he4 h223 h5503 h862117 E hp hd mins) (by decide +kernel)
    by_cases heq127 : c = 127
    · subst c
      rcases (branch223_cutoffs_of_balance hP hm4 he4 h223 E).2 p hp hd with rfl | hlo
      · exact ((by decide : ¬ 127 ≤ 43) (mins 43 (by decide) (by decide) (by decide) (by decide))).elim
      · exact far (N := 452881) (by decide) hlo (by decide +kernel)
    by_cases heq241 : c = 241
    · subst c
      exact far (N := 493567) (by decide) (h241 p hp hd mins) (by decide +kernel)
    by_cases heq967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      subst p
      decide +kernel
    by_cases heq1933 : c = 1933
    · subst c
      have eq := F3 1933 (by decide) (by decide) (by decide) p hp 862117 h862117 hd (by decide)
      subst p
      exact ((by decide : ¬ 1933 ≤ 223) (mins 223 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases heq8191 : c = 8191
    · subst c
      have eq := F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381 hd (by decide)
      subst p
      decide +kernel
    by_cases heq16381 : c = 16381
    · subst c
      exact far (N := 720763) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inl rfl)) hd mins)
        (by decide +kernel)
    by_cases heq5323 : c = 5323
    · subst c
      exact far (N := 234211) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inl rfl) hd mins)
        (by decide +kernel)
    by_cases heq117127 : c = 117127
    · subst c
      exact far (N := 5153587) (by decide)
        (three_assigned_source_bounds (hP p hp).1 (hP p hp).2 (Or.inr (Or.inr rfl)) hd mins)
        (by decide +kernel)
    by_cases heq131071 : c = 131071
    · subst c
      exact far (N := 4194271) (by decide) (assigned131071_ge (hP p hp).1 (hP p hp).2 hd mins) (by decide +kernel)
    exact (hne (by simp only [weight, heq3, heq5, heq31, heq61, heq7, heq223, heq862117, heq43, heq5503, heq127, heq241, heq967, heq1933, heq8191, heq16381, heq5323, heq117127, heq131071, if_false])).elim
  have hB : ∀ q ∈ P, W q ≤ weight q ∧ weight q ≤ B q :=
    fun q hq => weight_bounds (hP q hq).1.two_le
  obtain ⟨L, hLP, hLeaf, hmain⟩ := master_gen hP hK (by positivity : 0 < 11 ^ e) E weight hB step
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hD (p : ℕ) (hp : p ∈ L) : 1 ≤ weight p ∧ weight p ≤ B p :=
    ⟨weight_one p (hLp p hp).1.two_le, (hB p (hLP hp)).2⟩
  have hM := mersenne_product_after131071 weight (L := M) (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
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
  let C : ℚ := ((weight 3 * weight 7 * weight 31 * weight 127 * weight 8191 * weight 131071) * (262144 / 262142)) *
      ((weight 43 * weight 241 * weight 967 * weight 5323 * weight 117127 * weight 10307263) * fineRemainder)
  have hMpos : 0 ≤ (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191 * weight 131071) * (262144 / 262142) := by
    have h3 : 0 ≤ weight 3 := zero_le_one.trans (weight_one 3 (by decide))
    have h7 : 0 ≤ weight 7 := zero_le_one.trans (weight_one 7 (by decide))
    have h31 : 0 ≤ weight 31 := zero_le_one.trans (weight_one 31 (by decide))
    have h127 : 0 ≤ weight 127 := zero_le_one.trans (weight_one 127 (by decide))
    have h8191 : 0 ≤ weight 8191 := zero_le_one.trans (weight_one 8191 (by decide))
    have h131071 : 0 ≤ weight 131071 := zero_le_one.trans (weight_one 131071 (by decide))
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
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm22)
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

/-- The 862117 branch of H1 of PR 48191 forces 58321, even with both
117127 and 131071 allowed. -/
theorem forced_58321 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h223 : 223 ∣ n) (h1933 : 1933 ∣ n) (h862117 : 862117 ∣ n) :
    58321 ∣ n := by
  by_contra hno
  obtain ⟨h5503, h16381, _, _⟩ := OMA.Erdos1052Z11ForceAt862117.forced_862117
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  obtain ⟨hz, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzP : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzP (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have dividesN {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h223P := memP (by decide : Nat.Prime 223) (by decide) (by decide) h223
  exact exclude_of_source241 hP hm he hm4 hm28 he4 (fun hp => h13 (dividesN hp))
    h223P (memP (by norm_num) (by decide) (by decide) h1933)
    (memP prime862117 (by decide) (by decide) h862117)
    (memP (by norm_num) (by decide) (by decide) h5503)
    (memP (by norm_num) (by decide) (by decide) h16381) E
    (fun p hp hd hm => source241_assigned_ge hP hm4 he4 h223P E
      (fun hp => hno (dividesN hp)) hp hd hm)

end OMA.Erdos1052Z11Force58321With862117
