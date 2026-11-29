import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1

/-!
For a unitary perfect number with repeated odd prime 41, if the exponent of
two is 2 modulo 4 and divisible by 3, the factor 2^m+1 already supplies 13.
Thus 13 has no simple supplier and 13 is the unique simple supplier of 7.
A weight bound on the remaining primes then gives a strict upper bound of 2
for the product in every case with m ≥ 22 and repeated exponent e ≥ 32.
-/

namespace Z41Direct


open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg mersenne_small tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 lower_kill far_step kept_parent_form table_close kk_le)

private def b13 : ℚ := 14 / 13
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (32001 / 31999)
private def b1303 : ℚ := (1304 / 1303) * (80001 / 79999)
private def b163 : ℚ := (164 / 163) * b1303
private def b3361 : ℚ := (3362 / 3361) * (100001 / 99999)
private def leafTail : ℚ :=
  ((2825761 / 2825758) * (2205472 / 2205470)) * ((1721344 / 1721342) * (335872 / 335870))
private def leafCap : ℚ :=
  (b163 * b3361 * (41984 / 41982) * (53792 / 53790)) * leafTail

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
  if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 1303 then b1303 else
  if p = 3361 then b3361 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  rcases eq_or_ne p 7 with rfl | h7
  · norm_num [weight, b7, b13]
  rcases eq_or_ne p 13 with rfl | h13
  · norm_num [weight, b13]
  rcases eq_or_ne p 127 with rfl | h127
  · norm_num [weight, b127]
  rcases eq_or_ne p 163 with rfl | h163
  · norm_num [weight, b163, b1303]
  rcases eq_or_ne p 1303 with rfl | h1303
  · norm_num [weight, b1303]
  rcases eq_or_ne p 3361 with rfl | h3361
  · norm_num [weight, b3361]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31, if_neg h127,
    if_neg h163, if_neg h1303, if_neg h3361]
  exact ⟨one_add_le_B hp, le_rfl⟩


set_option maxHeartbeats 1200000 in
private theorem supplier127_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 127 ∣ p + 1) (hsq : ¬ 127 * 127 ∣ p + 1)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({41} : Finset ℕ) → r ∣ p + 1 → 127 ≤ r) :
    32000 ≤ p := by
  rcases kept_parent_form (by norm_num : Nat.Prime 127) (by decide) hd hsq hodd hl with
    ⟨i, j, hij⟩ | hfar
  · have he : p = 127 * (2 ^ i * 41 ^ j) - 1 := by omega
    by_cases h0 : j = 0
    · subst j
      rw [pow_zero, mul_one] at he
      by_cases hi : i < 8
      · rw [he] at hp
        interval_cases i <;> norm_num at hp
      · have hpow : 2 ^ 8 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hpow
        omega
    by_cases h1 : j = 1
    · subst j
      rw [pow_one] at he
      by_cases hi : i < 3
      · rw [he] at hp
        interval_cases i <;> norm_num at hp
      · have hpow : 2 ^ 3 ≤ (2 : ℕ) ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hpow
        have hbig := Nat.mul_le_mul_right 41 hpow
        norm_num at hbig
        clear * - hbig he
        omega
    have hj : 41 ^ 2 ≤ (41 : ℕ) ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hi : 1 ≤ (2 : ℕ) ^ i := pow_pos (by decide : 0 < (2 : ℕ)) i
    have hbig := Nat.mul_le_mul hi hj
    norm_num at hbig
    clear * - hbig he
    omega
  · omega

set_option maxHeartbeats 1200000 in
private theorem supplier163_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 163 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) :
    p = 1303 ∨ 8000 ≤ p := by
  by_contra! hb
  obtain ⟨k, hk⟩ := hd
  have hki : k < 50 := by clear * - hb hk; omega
  obtain rfl : p = 163 * k - 1 := by omega
  interval_cases k <;> norm_num at hodd <;> norm_num at h3 <;> norm_num at h5 <;>
    norm_num at h7 <;> norm_num at h13 <;> norm_num at hp
  all_goals omega

set_option maxHeartbeats 1200000 in
private theorem supplier1303_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 1303 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) :
    80000 ≤ p := by
  by_contra! hb
  obtain ⟨k, hk⟩ := hd
  have hki : k < 62 := by clear * - hb hk; omega
  obtain rfl : p = 1303 * k - 1 := by omega
  interval_cases k <;> norm_num at hodd <;> norm_num at h3 <;> norm_num at h5 <;>
    norm_num at h7 <;> norm_num at h13 <;> norm_num at h11 <;> norm_num at hp

set_option maxHeartbeats 1200000 in
private theorem supplier3361_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 3361 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1)
    (h7 : ¬ 7 ∣ p + 1) (h13 : ¬ 13 ∣ p + 1) :
    100000 ≤ p := by
  by_contra! hb
  obtain ⟨k, hk⟩ := hd
  have hki : k < 30 := by clear * - hb hk; omega
  obtain rfl : p = 3361 * k - 1 := by omega
  interval_cases k <;> norm_num at hodd <;> norm_num at h3 <;> norm_num at h5 <;>
    norm_num at h7 <;> norm_num at h13 <;> norm_num at hp
/-- Bound the leaves after removing the specified primes from the first three fibers. -/
private theorem zleaves_except_set {z s s2 s3 : ℕ} {excluded : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ excluded)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → (2 ^ k * z ^ 2 - 1).Prime → 2 ^ k * z ^ 2 - 1 ∈ excluded)
    (hs3 : ∀ k : ℕ, 1 ≤ k → k ≤ s3 → ¬ (2 ^ k * z ^ 3 - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ∉ excluded),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      (((z : ℚ) ^ 4 / ((z : ℚ) ^ 4 - 3)) *
        (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) / (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) - 2))) *
        ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hu2 : 3 ≤ 2 ^ s2 * z ^ 2 :=
    le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
      (Nat.le_mul_of_pos_left (z ^ 2) (pow_pos (by norm_num) s2))
  have key : ∀ T : Finset ℕ,
      (∀ x ∈ T, x ∈ L ∧ x ∉ excluded ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (((z : ℚ) ^ 4 / ((z : ℚ) ^ 4 - 3)) *
        (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) / (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) - 2))) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hexp {k j i : ℕ} : z ^ i ∣ 2 ^ k * z ^ j ↔ i ≤ j := by
      constructor
      · intro hd
        by_contra! hj
        have he : z ^ i = z ^ j * z ^ (i - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [he, mul_comm (2 ^ k)] at hd
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega))
          (Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hd))
      · exact fun hi => Dvd.dvd.mul_left (pow_dvd_pow z hi) _
    let R := T.filter (fun x => ¬ z ^ 4 ∣ x + 1)
    let S := R.filter (fun x => ¬ z ^ 3 ∣ x + 1)
    have hA : ∏ x ∈ T.filter (fun x => z ^ 4 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 4 / ((z : ℚ) ^ 4 - 3) :=
      zleaf_bound (z := z) (by omega) 4 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, _, hkj⟩ := hT x hx1
        exact ⟨k, j, hk, hexp.mp (hkj ▸ hzz), hkj⟩)
    have hu3 : 3 ≤ 2 ^ s3 * z ^ 3 :=
      le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
        (Nat.le_mul_of_pos_left (z ^ 3) (pow_pos (by norm_num) s3))
    have hB3 : ∏ x ∈ R.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((2 ^ s3 * z ^ 3 : ℕ) : ℚ) / (((2 ^ s3 * z ^ 3 : ℕ) : ℚ) - 2) :=
      fiber_bound hu3 _ (fun x hx => by
        obtain ⟨hxR, hz3⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxT, hnz4⟩ := Finset.mem_filter.mp hxR
        obtain ⟨hxL, _, k, j, hk, _, hkj⟩ := hT x hxT
        have hj3 : 3 ≤ j := hexp.mp (hkj ▸ hz3)
        have hj4 : ¬ 4 ≤ j := fun h => hnz4 (hkj.symm ▸ hexp.mpr h)
        have hjeq : j = 3 := by omega
        rw [hjeq] at hkj
        have hks : s3 < k := by
          by_contra! hle
          have hxeq : x = 2 ^ k * z ^ 3 - 1 := by rw [← hkj, Nat.add_sub_cancel]
          exact hs3 k hk hle (hxeq ▸ (hLp x hxL).1)
        refine ⟨k - s3, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB2 : ∏ x ∈ S.filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxR, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxT, _⟩ := Finset.mem_filter.mp hxR
        obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hxT
        have h1 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          rw [hkj, pow_one, pow_two] at hz2
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hz2)
        have h2 : j ≤ 2 := by
          by_contra hgt
          apply hz3
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        have hj2 : j = 2 := by omega
        rw [hj2] at hkj
        have hks : s2 < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z ^ 2 - 1 := by omega
          apply hxex
          rw [hx']
          exact hs2 k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB1 : ∏ x ∈ S.filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxR, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxT, _⟩ := Finset.mem_filter.mp hxR
          obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hxT
          have hj1 : j = 1 := by
            by_contra hne
            apply hzz
            rw [hkj]
            exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
          rw [hj1, pow_one] at hkj
          have hks : s < k := by
            by_contra hle
            have hx' : x = 2 ^ k * z - 1 := by omega
            apply hxex
            rw [hx']
            exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
          refine ⟨k - s, by omega, ?_⟩
          rw [hkj, ← mul_assoc, ← pow_add]
          congr 2
          omega)
    have hn : ∀ S : Finset ℕ, S ⊆ T → (0 : ℚ) ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun S hS => Finset.prod_nonneg fun x hx => hB0 x (hT x (hS hx)).1
    have h125 : (125 : ℚ) ≤ (z : ℚ) ^ 3 := by
      have h' : 125 ≤ z ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hz5 3)
      exact_mod_cast h'
    have hu2q : (3 : ℚ) ≤ ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) := by exact_mod_cast hu2
    have hu3q : (3 : ℚ) ≤ ((2 ^ s3 * z ^ 3 : ℕ) : ℚ) := by exact_mod_cast hu3
    have hz4q : (4 : ℚ) ≤ (z : ℚ) ^ 4 := by
      have h : 4 ≤ z ^ 4 := le_trans (by omega : 4 ≤ z) (Nat.le_self_pow (by norm_num) z)
      exact_mod_cast h
    have hR : R ⊆ T := Finset.filter_subset _ _
    have hS : S ⊆ T := (Finset.filter_subset _ _).trans hR
    have hsplit : ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
        (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => z ^ 2 ∣ x + 1)]
      exact mul_le_mul hB2 hB1 (hn _ ((Finset.filter_subset _ _).trans hS))
        (div_nonneg (by positivity) (by linarith))
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 4 ∣ x + 1)]
    change _ * (∏ x ∈ R, _) ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun x => z ^ 3 ∣ x + 1)]
    change _ * (_ * (∏ x ∈ S, _)) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul
      (mul_le_mul hA hB3 (hn _ ((Finset.filter_subset _ _).trans hR))
        (div_nonneg (by positivity) (by linarith))) hsplit (hn S hS)
      (mul_nonneg (div_nonneg (by positivity) (by linarith))
        (div_nonneg (by positivity) (by linarith)))
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

private theorem leaves41 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 13 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hthird : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ¬ (2 ^ k * 41 ^ 3 - 1).Prime := by
    intro k hk hk5 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 13) (s2 := 10) (s3 := 5) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hthird hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ T ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hT : ∀ x ∈ T, 1 ≤ weight x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, b163, b1303, b3361]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ T, weight x) * ∏ x ∈ R, weight x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight x = b163 * b3361 * (41984 / 41982) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b163, b1303, b3361]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [b163, b1303, b3361]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

private theorem mersenne_bound {U : Finset ℕ}
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hb : ∀ p ∈ U, 1 ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1)) :
    ∏ p ∈ U, weight p ≤ (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) *
      ((131072 / 131070) * (131072 / 131071)) := by
  classical
  let T : Finset ℕ := {3, 7, 31, 127, 8191, 131071}
  let R := U.filter (fun p => p ∉ T)
  have hR {p : ℕ} (hpR : p ∈ R) : p ∈ U := (Finset.mem_filter.mp hpR).1
  have hl : ∀ p ∈ R, 524287 ≤ p := by
    intro p hpR
    obtain ⟨hpU, hpT⟩ := Finset.mem_filter.mp hpR
    obtain ⟨k, hk⟩ := hf p hpU
    have hpP := hp p hpU
    have hplo : 8191 ≤ p := by
      by_contra! hlt
      apply hpT
      rcases mersenne_small hpP hk hlt with rfl | rfl | rfl | rfl <;> decide
    by_contra! hlt
    have hk13 : 13 ≤ k := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h2
      omega
    have hk19 : k < 19 := by
      by_contra! hs
      have h2 : (2 : ℕ) ^ 19 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hs
      norm_num at h2
      omega
    have hpeq : p = 2 ^ k - 1 := by rw [← hk, Nat.add_sub_cancel]
    interval_cases k <;> rw [hpeq] at hpT hpP <;> first | exact hpT (by decide) | norm_num at hpP
  have hgap : ∀ p ∈ R, ∀ q ∈ R, p < q → 2 * p + 1 ≤ q := by
    intro p hpR q hqR hpq
    obtain ⟨i, hi⟩ := hf p (hR hpR)
    obtain ⟨j, hj⟩ := hf q (hR hqR)
    have hij : i < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
      omega
    have hpow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hpow
    omega
  have htail : ∏ p ∈ R, weight p ≤ (131072 / 131071 : ℚ) := by
    refine (Finset.prod_le_prod (fun p hpR => zero_le_one.trans (hb p (hR hpR)).1)
      (fun p hpR => (hb p (hR hpR)).2)).trans ?_
    have ht := tail_bound R.card R 524287 rfl (by decide) hl hgap
    norm_num at ht ⊢
    exact ht
  have hsub : U ⊆ T ∪ R := by
    intro p hpU
    by_cases hin : p ∈ T
    · exact Finset.mem_union_left _ hin
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, hin⟩)
  have hT : ∀ p ∈ T, 1 ≤ weight p := by
    intro p hpT
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hpT
    rcases hpT with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [weight, b7, b13, b127]
  have hprod : ∏ p ∈ U, weight p ≤ (∏ p ∈ T, weight p) * ∏ p ∈ R, weight p := by
    have hd : Disjoint T R := Finset.disjoint_left.mpr (fun p hpT hpR => (Finset.mem_filter.mp hpR).2 hpT)
    rw [← Finset.prod_union hd]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hpU => zero_le_one.trans (hb p hpU).1)
      (fun p hpTR _ => (Finset.mem_union.mp hpTR).elim (hT p) (fun hpR => (hb p (hR hpR)).1))
  have htprod : ∏ p ∈ T, weight p = (weight 3 * weight 7 * weight 31 * weight 127 * weight 8191) *
      (131072 / 131070) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show weight 131071 = (131072 / 131070 : ℚ) by norm_num [weight]]
    ring
  have h0 : 0 ≤ ∏ p ∈ T, weight p := Finset.prod_nonneg (fun p hpT => zero_le_one.trans (hT p hpT))
  exact hprod.trans ((mul_le_mul_of_nonneg_left htail h0).trans (le_of_eq (by rw [htprod, mul_assoc])))


private theorem excludes_root_13 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (hroot : 13 ∣ 2 ^ m + 1) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, F2, F3, F4, _, F6, _, _⟩ := facts hP hK E
  have h13 := F2 13 (by norm_num) (by decide) (by decide) hroot
  have h7 := F1 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3 h5 h7 h13 h31
  have hn11 : 11 ∉ P := by
    intro h11
    refine lower_kill hP hz E (S := {3, 5, 7, 13, 11}) ?_ ?_
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num [Finset.prod_insert, Finset.prod_singleton]
  have h7src {p : ℕ} (hp : p ∈ P) (hd : 7 ∣ p + 1) : p = 13 :=
    F3 7 (by norm_num) (by decide) (by decide) p hp 13 h13 hd (by decide)
  have h13no {p : ℕ} (hp : p ∈ P) : ¬ 13 ∣ p + 1 :=
    F4 13 (by norm_num) (by decide) (by decide) hroot p hp
  have hbanned {p c : ℕ} (hp : p ∈ P) (hc : 127 ≤ c) (hcd : c ∣ p + 1) :
      (¬ 3 ∣ p + 1) ∧ (¬ 7 ∣ p + 1) := by
    have hcp := Nat.le_of_dvd (Nat.succ_pos p) hcd
    constructor
    · intro hd
      have heq := h3src p hp hd
      omega
    · intro hd
      have heq := h7src hp hd
      omega
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun eq => hn31 (eq ▸ hp))
  have hchain : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
    have hwp := (hBd p hp).2
    by_cases h3' : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5' : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7' : c = 7
    · subst c
      rw [h7src hp hd]
      norm_num [weight, b7, b13]
    by_cases h13' : c = 13
    · subst c
      exact (h13no hp hd).elim
    by_cases h127' : c = 127
    · subst c
      have hsq := F6 127 (by norm_num) (by decide) (by decide) p hp
      have hfar := supplier127_bound hpp hodd hd hsq hl
      exact far_step (c := 127) (N := 32000) (by decide) hfar hwp
        (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      obtain ⟨h3p, h7p⟩ := hbanned hp (by decide) hd
      rcases supplier163_bound hpp hodd hd h3p (h5no p hp) h7p (h13no hp) with rfl | hfar
      · norm_num [weight, b163, b1303]
      · exact far_step (c := 163) (N := 8000) (by decide) hfar hwp
          (by norm_num [weight, b163, b1303])
    by_cases h1303' : c = 1303
    · subst c
      obtain ⟨h3p, h7p⟩ := hbanned hp (by decide) hd
      have h11p : ¬ 11 ∣ p + 1 := fun d =>
        hn11 (F1 11 (by norm_num) (by decide) (by decide) p hp d)
      have hfar := supplier1303_bound hpp hodd hd h3p (h5no p hp) h7p (h13no hp) h11p
      exact far_step (c := 1303) (N := 80000) (by decide) hfar hwp
        (by norm_num [weight, b1303])
    by_cases h3361' : c = 3361
    · subst c
      obtain ⟨h3p, h7p⟩ := hbanned hp (by decide) hd
      have hfar := supplier3361_bound hpp hodd hd h3p (h5no p hp) h7p (h13no hp)
      exact far_step (c := 3361) (N := 100000) (by decide) hfar hwp
        (by norm_num [weight, b3361])
    have h31 : c ≠ 31 := fun eq => hn31 (eq ▸ hc)
    exact (hne (by simp [weight, h3', h5', h7', h13', h31, h127', h163', h1303', h3361'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd hchain
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight 3 * weight 7 * weight 31 *
    weight 127 * weight 8191) * ((131072 / 131070) * (131072 / 131071))
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hM : ∏ x ∈ U, weight x ≤ C := by
    apply mersenne_bound
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight x ≤ leafCap :=
    leaves41 hL hf hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b127]
  have hX : ∏ x ∈ L, weight x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by
    norm_num [C, weight, b7, b13, b127, leafCap,
      leafTail, b163, b1303, b3361]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he) hC0
    (by norm_num [leafCap, leafTail, b163, b1303, b3361])
    (le_refl (leafCap)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


/-- The branch in which three divides the exponent of two has exponent at most 21. -/
theorem exponent_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (hthree : 3 ∣ padicValNat 2 n) : padicValNat 2 n ≤ 21 := by
  by_contra! hlarge
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩)
    (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 41 :=
    Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
  have hm12 : padicValNat 2 n % 12 = 6 := by omega
  have hroot : 13 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hk : padicValNat 2 n = 12 * (padicValNat 2 n / 12) + 6 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, hk, pow_add, pow_mul]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  exact excludes_root_13 hP E h4 (by omega) he32 hroot

end Z41Direct

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1.H1 := by
  refine ⟨21, ?_⟩
  intro n h hS he _ _ h4 _ _ _ hthree _ _
  exact Z41Direct.exponent_le h hS he h4 hthree
