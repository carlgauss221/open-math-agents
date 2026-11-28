import Erdos1052H2Z53SmallPrimes

/-!
# Further forced divisors in the H2 case z = 53

In the branch containing 3301, the simple primes also include 8191 and
at least one of 13567, 16381 and 26407. The odd half of the 2-exponent is
coprime to 3 in this branch. In the branch containing 3391, at least one
of 6781, 8191 and 13567 occurs, and 6781 and 8191 cannot occur together.
-/

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kept_parent_form)

theorem supplier_3301_lower {p : ℕ} (hp : p.Prime) (hd : 3301 ∣ p + 1) :
    26407 ≤ p := by
  by_contra! hl
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 7 := by omega
  obtain rfl : p = 3301 * k - 1 := by omega
  interval_cases k <;> norm_num at hp

/-- The first prime supplying 3391 is 6781; the next is 27127. -/
theorem supplier_3391_eq_or_large {p : ℕ} (hp : p.Prime) (hd : 3391 ∣ p + 1) :
    p = 6781 ∨ 27127 ≤ p := by
  by_cases hl : 27127 ≤ p
  · exact Or.inr hl
  left
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 ≤ k := by omega
  have hkhi : k ≤ 7 := by omega
  obtain rfl : p = 3391 * k - 1 := by omega
  interval_cases k
  all_goals first | decide | norm_num at hp

/-- If 13567 is the least simple prime dividing the supplier's successor,
the supplier must be at least 46019263. -/
theorem supplier_13567_lower {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 13567 ∣ p + 1) (hsq : ¬13567 * 13567 ∣ p + 1)
    (hmin : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({53} : Finset ℕ) →
      t ∣ p + 1 → 13567 ≤ t) :
    46019263 ≤ p := by
  rcases kept_parent_form (z := 53) (show Nat.Prime 13567 by norm_num)
      (by decide) hd hsq hodd hmin with ⟨i, j, hf⟩ | hfar
  · by_contra! hsmall
    have hmul : 13567 * (2 ^ i * 53 ^ j) < 13567 * 3392 := by
      rw [← hf]
      exact Nat.succ_lt_succ hsmall
    have hij : 2 ^ i * 53 ^ j < 3392 := Nat.lt_of_mul_lt_mul_left hmul
    have hi : i < 12 := by
      by_contra! hi
      have h := (show (3392 : ℕ) ≤ 2 ^ 12 by decide).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi)
      exact (Nat.not_le.mpr hij) (h.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    have hj : j < 3 := by
      by_contra! hj
      have h := (show (3392 : ℕ) ≤ 53 ^ 3 by decide).trans
        (Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj)
      exact (Nat.not_le.mpr hij) (h.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have hpEq : p = 13567 * (2 ^ i * 53 ^ j) - 1 := by
      rw [← hf, Nat.add_sub_cancel]
    rw [hpEq] at hp
    interval_cases i <;> interval_cases j
    all_goals norm_num at hij
    all_goals norm_num at hp
  · exact Nat.succ_le_succ_iff.mp
      ((by decide : 46019263 + 1 ≤ 2 * 13567 * (13567 + 1)).trans hfar)

private theorem zleaves_except_set {z s s2 : ℕ} {excluded : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ excluded)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → (2 ^ k * z ^ 2 - 1).Prime → 2 ^ k * z ^ 2 - 1 ∈ excluded) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ∉ excluded),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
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
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hA : ∏ x ∈ T.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
      zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, hj, hkj⟩ := hT x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj2 : j ≤ 2 := by omega
        have h3 : z ^ 3 = z ^ j * z ^ (3 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkj, h3, mul_comm (2 ^ k)] at hzz
        have hd : z ^ (3 - j) ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hzz
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega)) hd))
    have hB2 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hx2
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
    have hB1 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxL, hxex, k, j, hk, hj, hkj⟩ := hT x hx2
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
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (T.filter (fun x => ¬ z ^ 3 ∣ x + 1))
        (fun x => z ^ 2 ∣ x + 1)]
    refine mul_le_mul hA (mul_le_mul hB2 hB1 ?_ ?_) ?_ ?_
    · exact hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
    · exact div_nonneg (by positivity) (by linarith)
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

end OMA.Erdos1052Z53With421

namespace OMA.Erdos1052Z53With421.Branch3301

open scoped BigOperators
open OMA.Erdos1052H2Bounds (mersenne_bound_without_8191)
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

private def b3301 : ℚ := (3302 / 3301) * (26408 / 26406)
private def b13 : ℚ := (14 / 13) * b3301
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := 128 / 127
private def b421 : ℚ := (422 / 421) * (53888 / 53886)
private def b211 : ℚ := (212 / 211) * b421
private def b13567 : ℚ := (13568 / 13567) * (46019264 / 46019262)
private def leafTail : ℚ := (148877 / 148874) * ((719104 / 719102) * (217088 / 217086))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 421 then b421 else if p = 211 then b211 else if p = 3301 then b3301 else
    if p = 13567 then b13567 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b3301]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b3301]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h421 : p = 421
  · subst p; norm_num [weight, b421]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, b211, b421]
  by_cases h3301 : p = 3301
  · subst p; norm_num [weight, b3301]
  by_cases h13567 : p = 13567
  · subst p; norm_num [weight, b13567]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h421, if_neg h211, if_neg h3301, if_neg h13567]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- Bound the leaves after removing the specified primes from the first two fibers. -/
private theorem leaves53 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53)
    (hn3391 : 3391 ∉ L)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤
      (b211 * b13567) * leafTail := by
  classical
  let Q := L.filter (fun x => 53 ∣ x + 1)
  let T : Finset ℕ := {211, 3391, 13567}
  let U : Finset ℕ := {211, 13567}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 53 - 1).Prime → 2 ^ k * 53 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (2 ^ k * 53 ^ 2 - 1).Prime → 2 ^ k * 53 ^ 2 - 1 ∈ T := by
    intro k hk hk8 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 53) (s := 12) (s2 := 8) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ U ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · apply Finset.mem_union_left
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · simp [U, h]
      · exact (hn3391 (h ▸ (Finset.mem_filter.mp hx).1)).elim
      · simp [U, h]
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h211 : 1 ≤ weight 211 := by
    norm_num [weight, b211, b421]
  have hT : ∀ x ∈ U, 1 ≤ weight x := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h211
    · norm_num [weight, b13567]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ U, weight x) * ∏ x ∈ R, weight x := by
    have hUT : U ⊆ T := by decide
    have hD : Disjoint U R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 (hUT hx))
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ U, weight x = b211 * b13567 := by
    dsimp only [U]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b13567]
  have hnonneg : 0 ≤ b211 * b13567 := by
    norm_num [b211, b421, b13567]
  rw [htW] at hQheight
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ hnonneg)
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- The branch with simple prime 3301 also contains 8191. -/
theorem mem_8191_of_mem_3301 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3301P : 3301 ∈ P) :
    8191 ∈ P := by
  classical
  by_contra hn8191
  have hn3391 : 3391 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he h127P h421P h3301P h
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpPr := (hP p hp).1
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight, b7, b13, b3301]
    by_cases h13 : c = 13
    · subst c
      have heq := F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301P hd (by decide)
      rw [heq]
      norm_num [weight, b13, b3301]
    by_cases h127 : c = 127
    · subst c
      have heq := F3 127 (by norm_num) (by decide) (by decide) p hp 3301 h3301P hd (by decide)
      subst p
      exact ((by decide : ¬ (127 : ℕ) ≤ 13) (hl 13 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight, b211, b421]
    by_cases h421 : c = 421
    · subst c
      have hfar : 53887 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar
        · have heq := F3 13 (by decide) (by decide) (by decide) 43783 hp 3301 h3301P (by decide) (by decide)
          exact ((by decide : ¬ (43783 : ℕ) = 3301) heq).elim
        · exact hfar
      exact far_step (c := 421) (N := 53887) (by decide) hfar hwp (by norm_num [weight, b421])
    by_cases h3301 : c = 3301
    · subst c
      exact far_step (c := 3301) (N := 26407) (by decide) (supplier_3301_lower hpPr hd)
        hwp (by norm_num [weight, b3301])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower hpPr (hpPr.eq_two_or_odd.resolve_left (hP p hp).2)
        hd (F6 13567 (by norm_num) (by decide) (by decide) p hp) hl
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weight, b13567])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h211, h421, h3301, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * (32768 / 32767)
  let D := (b211 * b13567) * leafTail
  have h7one : 1 ≤ weight 7 := by
    norm_num [weight, b7, b13, b3301]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_without_8191
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · exact fun hx => hn8191 (hLP (Finset.mem_filter.mp hx).1)
    · exact ⟨by norm_num [weight], h7one, by norm_num [weight], by norm_num [weight, b127]⟩
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ D := leaves53 hL hf (fun hx => hn3391 (hLP hx)) hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b3301, b127]
  have hD0 : 0 ≤ D := by
    norm_num [D, b211, b421, b13567, leafTail]
  have hX : ∏ x ∈ L, weight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 3 : ℕ) : ℚ) / ((53 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, weight, b7, b13, b3301, b127, b211, b421, b13567, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

end OMA.Erdos1052Z53With421.Branch3301

namespace OMA.Erdos1052Z53With421.Branch3391

open OMA.Erdos1052Z53With421
open scoped BigOperators
open OMA.Erdos1052H2Bounds (mersenne_bound_without_8191)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

private def b13 : ℚ := (14 / 13) * (43784 / 43782)
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (430784 / 430782)
private def b421 : ℚ := (422 / 421) * (43784 / 43782)
private def b211 : ℚ := (212 / 211) * b421
private def b3391 : ℚ := (3392 / 3391) * (27128 / 27126)
private def leafTail : ℚ := (148877 / 148874) * ((719104 / 719102) * (217088 / 217086))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 421 then b421 else if p = 211 then b211 else
    if p = 3391 then b3391 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h421 : p = 421
  · subst p; norm_num [weight, b421]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, b211, b421]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weight, b3391]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h421, if_neg h211, if_neg h3391]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- Bound the leaves after removing the specified primes from the first two fibers. -/
private theorem leaves53 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53)
    (hn13567 : 13567 ∉ L)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤
      (b211 * b3391) * leafTail := by
  classical
  let Q := L.filter (fun x => 53 ∣ x + 1)
  let T : Finset ℕ := {211, 3391, 13567}
  let U : Finset ℕ := {211, 3391}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 53 - 1).Prime → 2 ^ k * 53 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (2 ^ k * 53 ^ 2 - 1).Prime → 2 ^ k * 53 ^ 2 - 1 ∈ T := by
    intro k hk hk8 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 53) (s := 12) (s2 := 8) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ U ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · apply Finset.mem_union_left
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · simp [U, h]
      · simp [U, h]
      · exact (hn13567 (h ▸ (Finset.mem_filter.mp hx).1)).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h211 : 1 ≤ weight 211 := by
    norm_num [weight, b211, b421]
  have hT : ∀ x ∈ U, 1 ≤ weight x := by
    intro x hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h211
    · norm_num [weight, b3391]
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ U, weight x) * ∏ x ∈ R, weight x := by
    have hUT : U ⊆ T := by decide
    have hD : Disjoint U R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 (hUT hx))
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ U, weight x = b211 * b3391 := by
    dsimp only [U]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b3391]
  have hnonneg : 0 ≤ b211 * b3391 := by
    norm_num [b211, b421, b3391]
  rw [htW] at hQheight
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ hnonneg)
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- The branch with 3391 requires at least one of 6781, 8191 and 13567. -/
theorem mem_6781_or_8191_or_13567_of_mem_3391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) :
    6781 ∈ P ∨ 8191 ∈ P ∨ 13567 ∈ P := by
  classical
  by_contra! hno
  obtain ⟨hn6781, hn8191, hn13567⟩ := hno
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight, b7, b13]
    by_cases h13 : c = 13
    · subst c
      rcases supplier_13_eq_or_large hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 13) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b13])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight, b211, b421]
    by_cases h421 : c = 421
    · subst c
      have hfar : 43783 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar <;> omega
      exact far_step (c := 421) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b421])
    by_cases h3391 : c = 3391
    · subst c
      rcases supplier_3391_eq_or_large (hP p hp).1 hd with rfl | hfar
      · exact (hn6781 hp).elim
      · exact far_step (c := 3391) (N := 27127) (by decide) hfar hwp (by norm_num [weight, b3391])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h211, h421, h3391])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * (32768 / 32767)
  let D := (b211 * b3391) * leafTail
  have h7one : 1 ≤ weight 7 := by
    norm_num [weight, b7, b13]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ C := by
    apply mersenne_bound_without_8191
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · exact fun hx => hn8191 (hLP (Finset.mem_filter.mp hx).1)
    · exact ⟨by norm_num [weight], h7one, by norm_num [weight], by norm_num [weight, b127]⟩
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ D := leaves53 hL hf (fun hx => hn13567 (hLP hx)) hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b127]
  have hD0 : 0 ≤ D := by
    norm_num [D, b211, b421, b3391, leafTail]
  have hX : ∏ x ∈ L, weight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 3 : ℕ) : ℚ) / ((53 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, weight, b7, b13, b127, b211, b421, b3391, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- In the branch with 3391, simultaneous presence of 6781 and 8191 is
excluded by the lower abundance estimate alone. -/
theorem not_both_6781_and_8191_of_mem_3391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P)
    (h6781 : 6781 ∈ P) (h8191 : 8191 ∈ P) : False := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  let S : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcut : (2 : ℚ) ≤ (1 + 1 / (8468 : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  exact (by decide : ¬ (8468 : ℕ) < 8191)
    (lower_prod_cutoff hP hz E hS hcut 8191 h8191 (by decide))

end OMA.Erdos1052Z53With421.Branch3391

namespace OMA.Erdos1052Z53With421.BranchSources

open scoped BigOperators

private theorem power_eq_one_of_mod {q a d : ℕ}
    (h : a ^ d % q = 1 % q) : (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem no_root_of_odd_period {q a d : ℕ} (hd : Odd d)
    (ha : (a : ZMod q) ^ d = 1) (hq : (-1 : ZMod q) ≠ 1) (i : ℕ) :
    ¬ q ∣ a ^ i + 1 := by
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff (a ^ i + 1) q).mpr hdiv
  push_cast at hzero
  have hneg : (a : ZMod q) ^ i = -1 := eq_neg_of_add_eq_zero_left hzero
  have hz : ((a : ZMod q) ^ i) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
  rw [hneg, hd.neg_pow, one_pow] at hz
  exact hq hz

private theorem no_odd_period_root_of_dvd {q a d t e : ℕ} (hd : d ∣ e) (ht : Odd t)
    (hp : (a : ZMod q) ^ (d * t) = 1) (hq : (-1 : ZMod q) ≠ 1) :
    ¬ q ∣ a ^ e + 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_mul]
  rw [pow_mul] at hp
  exact no_root_of_odd_period ht (by simpa only [Nat.cast_pow] using hp) hq k

private theorem no_two_root_of_order5 {q k m : ℕ}
    (hk : Even k) (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10)
    (h1 : (2 : ZMod q) ^ (k * 5) = 1) (hn : (2 : ℕ) ^ k % q ≠ 1 % q) :
    ¬ q ∣ 2 ^ m + 1 := by
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ m + 1) q).mpr hdiv
  push_cast at hzero
  have hneg : (2 : ZMod q) ^ m = -1 := eq_neg_of_add_eq_zero_left hzero
  have hpow : ((2 : ZMod q) ^ k) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg, hk.neg_pow, one_pow]
  have hprime : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have horder : orderOf ((2 : ZMod q) ^ k) = 5 := by
    apply orderOf_eq_prime
    · rw [← pow_mul]
      exact h1
    · intro hone
      apply hn
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hone
  have h5 : 5 ∣ m := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow
  omega

private theorem supplier_of_mem {m e q : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hq : q.Prime) (hqP : q ∈ P) (h2 : ¬ q ∣ 2 ^ m + 1) (hz : ¬ q ∣ 53 ^ e + 1) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  rcases hq.dvd_mul.mp hprod with hpow | hprod
  · rcases hq.dvd_mul.mp hpow with hpow | hpow
    · exact (h2 hpow).elim
    · exact (hz (by simpa only [Nat.add_comm] using hpow)).elim
  · exact (Prime.dvd_finsetProd_iff hq.prime _).mp hprod

/-- These additional simple primes can only be supplied by another
simple prime in the balance. -/
theorem required_simple_supplier_of_branch_prime {m e q : ℕ} {P : Finset ℕ}
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm20 : m % 20 ≠ 10) (he : 32 ∣ e) (hqP : q ∈ P)
    (hq : q ∈ ({3301, 3391, 6781, 8191, 13567, 16381, 26407, 53887} : Finset ℕ)) :
    ∃ p ∈ P, q ∣ p + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact supplier_of_mem E (by norm_num) hqP
      (no_two_root_of_order5 (q := 3301) (k := 132) (by decide) hm4 hm20
        (power_eq_one_of_mod (q := 3301) (a := 2) (d := 132 * 5) (by
          rw [pow_mul, Nat.pow_mod]
          decide +kernel))
        (by decide +kernel))
      (no_odd_period_root_of_dvd (q := 3301) (a := 53) (t := 825) he (by decide)
        (power_eq_one_of_mod (q := 3301) (a := 53) (d := 32 * 825) (by
          rw [pow_mul, Nat.pow_mod]
          decide +kernel)) (by decide))
  · exact supplier_of_mem E (by norm_num) hqP
      (no_root_of_odd_period (q := 3391) (a := 2) (d := 113) (by decide)
        (power_eq_one_of_mod (q := 3391) (a := 2) (d := 113) (by decide +kernel))
        (by decide) m)
      (no_root_of_odd_period (q := 3391) (a := 53) (d := 113) (by decide)
        (power_eq_one_of_mod (q := 3391) (a := 53) (d := 113) (by decide +kernel))
        (by decide) e)
  · exact supplier_of_mem E (by norm_num) hqP
      (no_two_root_of_order5 (q := 6781) (k := 1356) (by decide) hm4 hm20
        (power_eq_one_of_mod (q := 6781) (a := 2) (d := 1356 * 5) (by
          rw [pow_mul, Nat.pow_mod]
          decide +kernel))
        (by decide +kernel))
      (no_odd_period_root_of_dvd (q := 6781) (a := 53) (t := 1695) he (by decide)
        (power_eq_one_of_mod (q := 6781) (a := 53) (d := 32 * 1695) (by
          rw [pow_mul, Nat.pow_mod]
          decide +kernel)) (by decide))
  · exact supplier_of_mem E (by norm_num) hqP
      (no_root_of_odd_period (q := 8191) (a := 2) (d := 13) (by decide)
        (power_eq_one_of_mod (q := 8191) (a := 2) (d := 13) (by decide +kernel))
        (by decide) m)
      (no_root_of_odd_period (q := 8191) (a := 53) (d := 819) (by decide)
        (power_eq_one_of_mod (q := 8191) (a := 53) (d := 819) (by decide +kernel))
        (by decide) e)
  · exact supplier_of_mem E (by norm_num) hqP
      (no_root_of_odd_period (q := 13567) (a := 2) (d := 6783) (by decide)
        (power_eq_one_of_mod (q := 13567) (a := 2) (d := 6783) (by decide +kernel))
        (by decide) m)
      (no_root_of_odd_period (q := 13567) (a := 53) (d := 6783) (by decide)
        (power_eq_one_of_mod (q := 13567) (a := 53) (d := 6783) (by decide +kernel))
        (by decide) e)
  · exact supplier_of_mem E (by norm_num) hqP
      (no_two_root_of_order5 (q := 16381) (k := 3276) (by decide) hm4 hm20
        (power_eq_one_of_mod (q := 16381) (a := 2) (d := 3276 * 5) (by
          rw [pow_mul, Nat.pow_mod]
          decide +kernel))
        (by decide +kernel))
      (no_root_of_odd_period (q := 16381) (a := 53) (d := 4095) (by decide)
        (power_eq_one_of_mod (q := 16381) (a := 53) (d := 4095) (by decide +kernel))
        (by decide) e)
  · exact supplier_of_mem E (by norm_num) hqP
      (no_root_of_odd_period (q := 26407) (a := 2) (d := 1467) (by decide)
        (power_eq_one_of_mod (q := 26407) (a := 2) (d := 1467) (by decide +kernel))
        (by decide) m)
      (no_root_of_odd_period (q := 26407) (a := 53) (d := 489) (by decide)
        (power_eq_one_of_mod (q := 26407) (a := 53) (d := 489) (by decide +kernel))
        (by decide) e)
  · exact supplier_of_mem E (by norm_num) hqP
      (no_root_of_odd_period (q := 53887) (a := 2) (d := 26943) (by decide)
        (power_eq_one_of_mod (q := 53887) (a := 2) (d := 26943) (by decide +kernel))
        (by decide) m)
      (no_odd_period_root_of_dvd (q := 53887) (a := 53) (t := 1283) he (by decide)
        (power_eq_one_of_mod (q := 53887) (a := 53) (d := 32 * 1283) (by
          rw [pow_mul, Nat.pow_mod]
          decide +kernel)) (by decide))

end OMA.Erdos1052Z53With421.BranchSources

namespace OMA.Erdos1052Z53With421.BranchSupplierCutoffs

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kept_parent_form setup5)

private theorem no_three_supplier {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hp : p ∈ P) (hp5 : p ≠ 5) : ¬ 3 ∣ p + 1 := by
  obtain ⟨_, _, _, h3src⟩ := setup5 hP (show Nat.Prime 53 by norm_num) (by decide) E hm
  exact fun hd => hp5 (h3src p hp hd)

/-- A source of 8191 is 16381 or at least 262111. -/
theorem supplier_8191_eq_or_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hp : p ∈ P) (hd : 8191 ∣ p + 1) :
    p = 16381 ∨ 262111 ≤ p := by
  by_cases hbig : 262111 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 ≤ k := by omega
  have hmul : 8191 * k < 8191 * 32 := by rw [← hk]; exact Nat.succ_lt_succ (by omega)
  have hkhi : k < 32 := Nat.lt_of_mul_lt_mul_left hmul
  have hPr := (hP p hp).1
  obtain ⟨_, _, h5no, _⟩ := setup5 hP (show Nat.Prime 53 by norm_num) (by decide) E hm
  have hn3 := no_three_supplier hP E hm hp (by omega)
  have hn5 := h5no p hp
  have hpEq : p = 8191 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  rw [hpEq] at hPr hn3 hn5 ⊢
  interval_cases k
  all_goals norm_num at hn3
  all_goals norm_num at hn5
  all_goals norm_num at hPr
  all_goals decide

/-- Any source of 6781 is at least 216991. -/
theorem supplier_6781_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e)
    (hp : p ∈ P) (hd : 6781 ∣ p + 1) :
    216991 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 ≤ k := by omega
  have hmul : 6781 * k < 6781 * 32 := by rw [← hk]; exact Nat.succ_lt_succ hsmall
  have hkhi : k < 32 := Nat.lt_of_mul_lt_mul_left hmul
  have hPr := (hP p hp).1
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hn3 := no_three_supplier hP E hm hp (by omega)
  have hn5 := h5no p hp
  have hK : ∀ r : ℕ, r.Prime → r ∣ 53 ^ e → r ∈ ({53} : Finset ℕ) :=
    fun r hr hrd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow hrd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm ha he
  have hn7 : ¬ 7 ∣ p + 1 := fun hd7 => by
    have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hd7 (by decide)
    omega
  have hpEq : p = 6781 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  rw [hpEq] at hPr hn3 hn5 hn7
  interval_cases k
  all_goals norm_num at hn3
  all_goals norm_num at hn5
  all_goals norm_num at hn7
  all_goals norm_num at hPr

/-- The first kept supplier of 3301 is 26407. The next must be at least
21799803. -/
theorem supplier_3301_eq_or_large {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 3301 ∣ p + 1) (hsq : ¬3301 * 3301 ∣ p + 1)
    (hmin : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({53} : Finset ℕ) →
      t ∣ p + 1 → 3301 ≤ t) :
    p = 26407 ∨ 21799803 ≤ p := by
  rcases kept_parent_form (z := 53) (show Nat.Prime 3301 by norm_num)
      (by decide) hd hsq hodd hmin with ⟨i, j, hf⟩ | hfar
  · by_cases hbig : 21799803 ≤ p
    · exact Or.inr hbig
    left
    have hmul : 3301 * (2 ^ i * 53 ^ j) < 3301 * 6604 := by
      rw [← hf]
      exact Nat.succ_lt_succ (by omega)
    have hij : 2 ^ i * 53 ^ j < 6604 := Nat.lt_of_mul_lt_mul_left hmul
    have hi : i < 13 := by
      by_contra! hi
      have h := (show (6604 : ℕ) ≤ 2 ^ 13 by decide).trans
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi)
      exact (Nat.not_le.mpr hij) (h.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    have hj : j < 3 := by
      by_contra! hj
      have h := (show (6604 : ℕ) ≤ 53 ^ 3 by decide).trans
        (Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj)
      exact (Nat.not_le.mpr hij) (h.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    have hpEq : p = 3301 * (2 ^ i * 53 ^ j) - 1 := by
      rw [← hf, Nat.add_sub_cancel]
    rw [hpEq] at hp ⊢
    interval_cases i <;> interval_cases j
    all_goals norm_num at hij
    all_goals norm_num at hp
    all_goals decide
  · exact Or.inr (Nat.succ_le_succ_iff.mp
      ((by decide : 21799803 + 1 ≤ 2 * 3301 * (3301 + 1)).trans hfar))

end OMA.Erdos1052Z53With421.BranchSupplierCutoffs


namespace OMA.Erdos1052Z53With421.Branch3301Next

open scoped BigOperators
open OMA.Erdos1052H2Bounds (mersenne_bound_without_8191)
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z53With421.BranchSupplierCutoffs
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

private def b3301 : ℚ := (3302 / 3301) * (21799804 / 21799802)
private def b13 : ℚ := (14 / 13) * b3301
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := 128 / 127
private def b421 : ℚ := (422 / 421) * (53888 / 53886)
private def b211 : ℚ := (212 / 211) * b421
private def b8191 : ℚ := (8192 / 8191) * (262112 / 262110)
private def leafTail : ℚ := (148877 / 148874) * ((719104 / 719102) * (217088 / 217086))

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 421 then b421 else if p = 211 then b211 else if p = 3301 then b3301 else
    if p = 8191 then b8191 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, b7, b13, b3301]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, b13, b3301]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h421 : p = 421
  · subst p; norm_num [weight, b421]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, b211, b421]
  by_cases h3301 : p = 3301
  · subst p; norm_num [weight, b3301]
  by_cases h8191 : p = 8191
  · subst p; norm_num [weight, b8191]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h421, if_neg h211, if_neg h3301, if_neg h8191]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- Bound the leaves after removing the specified primes from the first two fibers. -/
private theorem leaves53 {L : Finset ℕ}
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53)
    (hn3391 : 3391 ∉ L) (hn13567 : 13567 ∉ L)
    (hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤
      b211 * leafTail := by
  classical
  let Q := L.filter (fun x => 53 ∣ x + 1)
  let T : Finset ℕ := {211, 3391, 13567}
  let U : Finset ℕ := {211}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 53 - 1).Prime → 2 ^ k * 53 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → (2 ^ k * 53 ^ 2 - 1).Prime → 2 ^ k * 53 ^ 2 - 1 ∈ T := by
    intro k hk hk8 hp
    interval_cases k <;> norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 53) (s := 12) (s2 := 8) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ U ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · apply Finset.mem_union_left
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h | h
      · simp [U, h]
      · exact (hn3391 (h ▸ (Finset.mem_filter.mp hx).1)).elim
      · exact (hn13567 (h ▸ (Finset.mem_filter.mp hx).1)).elim
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have h211 : 1 ≤ weight 211 := by
    norm_num [weight, b211, b421]
  have hT : ∀ x ∈ U, 1 ≤ weight x := by
    intro x hx
    have h := Finset.mem_singleton.mp hx
    rw [h]
    exact h211
  have hQheight : ∏ x ∈ Q, weight x ≤ (∏ x ∈ U, weight x) * ∏ x ∈ R, weight x := by
    have hUT : U ⊆ T := by decide
    have hD : Disjoint U R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 (hUT hx))
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ U, weight x = b211 := by
    simp [U, weight]
  have hnonneg : 0 ≤ b211 := by
    norm_num [b211, b421]
  rw [htW] at hQheight
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ hnonneg)
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

private theorem mersenne_with_weight (β : ℕ → ℚ) (L : Finset ℕ)
    (hLp : ∀ q ∈ L, q.Prime) (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8191 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (32768 / 32767) * β 8191 := by
  classical
  by_cases hx : 8191 ∈ L
  · rw [← Finset.prod_erase_mul L β hx]
    have h := mersenne_bound_without_8191 β (L.erase 8191)
      (fun p hp => hLp p (Finset.mem_of_mem_erase hp))
      (fun p hp => hLm p (Finset.mem_of_mem_erase hp))
      (fun p hp => hLβ p (Finset.mem_of_mem_erase hp)) (by simp) h1
    exact mul_le_mul_of_nonneg_right h (zero_le_one.trans h8191)
  · have h := mersenne_bound_without_8191 β L hLp hLm hLβ hx h1
    apply h.trans
    have hb : 0 ≤ (β 3 * β 7 * β 31 * β 127) * (32768 / 32767) := by
      have h3 := zero_le_one.trans h1.1
      have h7 := zero_le_one.trans h1.2.1
      have h31 := zero_le_one.trans h1.2.2.1
      have h127 := zero_le_one.trans h1.2.2.2
      positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h8191 hb

/-- In the branch with 3301, at least one of 13567, 16381 and 26407 occurs. -/
theorem mem_13567_or_16381_or_26407_of_mem_3301 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3301P : 3301 ∈ P) :
    13567 ∈ P ∨ 16381 ∈ P ∨ 26407 ∈ P := by
  classical
  by_contra! hno
  obtain ⟨hn13567, hn16381, hn26407⟩ := hno
  have hn3391 : 3391 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he h127P h421P h3301P h
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hl hne
    have hpPr := (hP p hp).1
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight, b7, b13, b3301]
    by_cases h13 : c = 13
    · subst c
      have heq := F3 13 (by decide) (by decide) (by decide) p hp 3301 h3301P hd (by decide)
      rw [heq]
      norm_num [weight, b13, b3301]
    by_cases h127 : c = 127
    · subst c
      have heq := F3 127 (by norm_num) (by decide) (by decide) p hp 3301 h3301P hd (by decide)
      subst p
      exact ((by decide : ¬ (127 : ℕ) ≤ 13) (hl 13 (by decide) (by decide) (by decide) (by decide))).elim
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight, b211, b421]
    by_cases h421 : c = 421
    · subst c
      have hfar : 53887 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he h127P h421P hp hd with rfl | hfar
        · have heq := F3 13 (by decide) (by decide) (by decide) 43783 hp 3301 h3301P (by decide) (by decide)
          exact ((by decide : ¬ (43783 : ℕ) = 3301) heq).elim
        · exact hfar
      exact far_step (c := 421) (N := 53887) (by decide) hfar hwp (by norm_num [weight, b421])
    by_cases h3301 : c = 3301
    · subst c
      rcases supplier_3301_eq_or_large hpPr (hpPr.eq_two_or_odd.resolve_left (hP p hp).2)
        hd (F6 3301 (by norm_num) (by decide) (by decide) p hp) hl with rfl | hfar
      · exact (hn26407 hp).elim
      · exact far_step (c := 3301) (N := 21799803) (by decide) hfar hwp
          (by norm_num [weight, b3301])
    by_cases h8191 : c = 8191
    · subst c
      rcases supplier_8191_eq_or_large hP E hm4 hp hd with rfl | hfar
      · exact (hn16381 hp).elim
      · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp
          (by norm_num [weight, b8191])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h211, h421, h3301, h8191])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧
      weight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (weight 3 * weight 7 * weight 31 * weight 127) * (32768 / 32767) * weight 8191
  let D := b211 * leafTail
  have h7one : 1 ≤ weight 7 := by
    norm_num [weight, b7, b13, b3301]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ C := by
    apply mersenne_with_weight
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx
      obtain ⟨h1,h2⟩ := hβ x (Finset.mem_filter.mp hx).1
      exact ⟨zero_lt_one.trans_le h1, h2⟩
    · exact ⟨by norm_num [weight], h7one, by norm_num [weight], by norm_num [weight, b127]⟩
    · norm_num [weight, b8191]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ D := leaves53 hL hf (fun hx => hn3391 (hLP hx)) (fun hx => hn13567 (hLP hx)) hβ
  have hC0 : 0 ≤ C := by
    norm_num [C, weight, b7, b13, b3301, b127, b8191]
  have hD0 : 0 ≤ D := by
    norm_num [D, b211, b421, b8191, leafTail]
  have hX : ∏ x ∈ L, weight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 3 : ℕ) : ℚ) / ((53 ^ 3 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, weight, b7, b13, b3301, b127, b211, b421, b8191, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

end OMA.Erdos1052Z53With421.Branch3301Next

namespace OMA.Erdos1052Z53With421.BranchAbundanceLower

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z83 (lower_prod_cutoff)

def core3301 : Finset ℕ := insert 8191 (insert 3301 requiredSimplePrimes)

/-- Lower bounds on every other simple prime, depending on which of the
three alternatives in the 3301 branch occur. -/
theorem cutoffs_3301 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (ha : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3301 : 3301 ∈ P) :
    (∀ p ∈ P, p ∉ core3301 → 7385 ≤ p) ∧
    (13567 ∈ P → ∀ p ∈ P, p ∉ insert 13567 core3301 → 16204 ≤ p) ∧
    (16381 ∈ P → ∀ p ∈ P, p ∉ insert 16381 core3301 → 13446 ≤ p) ∧
    (26407 ∈ P → ∀ p ∈ P, p ∉ insert 26407 core3301 → 10251 ≤ p) ∧
    (13567 ∈ P → 16381 ∈ P → ∀ p ∈ P, p ∉ insert 13567 (insert 16381 core3301) → 1498986 ≤ p) ∧
    (13567 ∈ P → 26407 ∈ P → ∀ p ∈ P, p ∉ insert 13567 (insert 26407 core3301) → 41940 ≤ p) ∧
    (16381 ∈ P → 26407 ∈ P → ∀ p ∈ P, p ∉ insert 16381 (insert 26407 core3301) → 27394 ≤ p) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm ha he
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h8191 := Branch3301.mem_8191_of_mem_3301 hP hzP E hm ha he h127 h421 h3301
  have hS : core3301 ⊆ P := by
    intro p hp
    simp only [core3301, requiredSimplePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have solve_cutoff {S : Finset ℕ} {b : ℕ} (hSP : S ⊆ P)
      (hnum : (2 : ℚ) ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
      ∀ p ∈ P, p ∉ S → b + 1 ≤ p :=
    fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP hz E hSP hnum p hp hn)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact solve_cutoff (b := 7384) hS (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])
  · intro h
    exact solve_cutoff (b := 16203) (Finset.insert_subset h hS)
      (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])
  · intro h
    exact solve_cutoff (b := 13445) (Finset.insert_subset h hS)
      (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])
  · intro h
    exact solve_cutoff (b := 10250) (Finset.insert_subset h hS)
      (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])
  · intro h1 h2
    exact solve_cutoff (b := 1498985) (Finset.insert_subset h1 (Finset.insert_subset h2 hS))
      (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])
  · intro h1 h2
    exact solve_cutoff (b := 41939) (Finset.insert_subset h1 (Finset.insert_subset h2 hS))
      (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])
  · intro h1 h2
    exact solve_cutoff (b := 27393) (Finset.insert_subset h1 (Finset.insert_subset h2 hS))
      (by norm_num [core3301, requiredSimplePrimes, Finset.prod_insert])

/-- If a simple prime supplies 13, the odd half of the 2-exponent
cannot be divisible by 3. The primes 3301 and 43783 both supply 13. -/
theorem three_not_dvd_half_of_supplier_13 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm : m % 4 = 2) (hp : p ∈ P) (h13p : 13 ∣ p + 1) :
    ¬ 3 ∣ m / 2 := by
  intro h3
  obtain ⟨k, hk⟩ := h3
  have hm6 : m = 6 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
  have h13r : 13 ∣ 2 ^ m + 1 := by
    rw [hm6, pow_mul]
    have hu := hkodd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 6) 1
    rw [one_pow] at hu
    exact (by decide : 13 ∣ (2 : ℕ) ^ 6 + 1).trans hu
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, F4, _, _, _, _⟩ := facts hP hK E
  exact F4 13 (by decide) (by decide) (by decide) h13r p hp h13p

end OMA.Erdos1052Z53With421.BranchAbundanceLower

namespace OMA.Erdos1052Z53With421

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The two remaining small-prime configurations for repeated prime 53. -/
theorem large_h2_prime_patterns {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) :
    (3301 ∣ n ∧ 8191 ∣ n ∧ (13567 ∣ n ∨ 16381 ∣ n ∨ 26407 ∣ n) ∧ ¬ 3 ∣ padicValNat 2 n / 2) ∨
    (3391 ∣ n ∧ (6781 ∣ n ∨ 8191 ∣ n ∨ 13567 ∣ n) ∧ ¬ (6781 ∣ n ∧ 8191 ∣ n)) := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he3 : 3 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  rcases Required3301Or3391.mem_3301_or_3391 hP hzP E h4 ha22 he3 h127 h421 with h3301 | h3391
  · have h8191 := Branch3301.mem_8191_of_mem_3301 hP hzP E h4 ha22 he3 h127 h421 h3301
    have hc := Branch3301Next.mem_13567_or_16381_or_26407_of_mem_3301 hP hzP E h4 ha22 he3 h127 h421 h3301
    have hn3 := BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E h4 h3301 (by decide)
    refine Or.inl ⟨dvd_of_mem 3301 h3301, dvd_of_mem 8191 h8191, ?_, hn3⟩
    exact Or.imp (dvd_of_mem 13567) (Or.imp (dvd_of_mem 16381) (dvd_of_mem 26407)) hc
  · have hc := Branch3391.mem_6781_or_8191_or_13567_of_mem_3391 hP hzP E h4 ha22 he3 h127 h421 h3391
    refine Or.inr ⟨dvd_of_mem 3391 h3391, Or.imp (dvd_of_mem 6781) (Or.imp (dvd_of_mem 8191) (dvd_of_mem 13567)) hc, ?_⟩
    rintro ⟨hd6781, hd8191⟩
    have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
    have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
    exact Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E h4 ha22 he3 h127 h421 h3391 h6781 h8191

end OMA.Erdos1052Z53With421
