import Erdos1052H2Z41Without1303

/-!
# Further divisors in the H2 case z = 41 without 1303

The balance forces 8521 and 8191. The product of the forced factors
also bounds the additional simple primes and their possible suppliers.
-/

namespace OMA.Erdos1052Z41Requires8521

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 nx7 nx13 nx127 far_step
    zleaves_except2 table_close kk_le)
open OMA.Erdos1052H2Bounds (mersenne_bound_sharp)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kept_parent_form)

-- In the absence of 8191, we allow the small 8521 parent of 4261.
private def b4261 (drop8191 : Bool) : ℚ :=
  (4262 / 4261) * (if drop8191 then 8522 / 8520 else 136352 / 136350)
private def b2131 (drop8191 : Bool) : ℚ := (2132 / 2131) * b4261 drop8191
private def b13 (drop8191 : Bool) : ℚ := (14 / 13) * b2131 drop8191
private def b7 (drop8191 : Bool) : ℚ := (8 / 7) * b13 drop8191
private def b127 : ℚ := (128 / 127) * (83312 / 83310)
private def b163 : ℚ := (164 / 163) * (26732 / 26730)
private def b3361 : ℚ := (3362 / 3361) * (853694 / 853692)
private def leafTail : ℚ := (68921 / 68918) * ((1721344 / 1721342) * (167936 / 167934))
private def leafCap : ℚ := (b163 * b3361 * (41984 / 41982) * (53792 / 53790)) * leafTail

private def weight (drop8191 : Bool) (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 drop8191 else
  if p = 13 then b13 drop8191 else if p = 31 then 1 else if p = 127 then b127 else
  if p = 163 then b163 else if p = 2131 then b2131 drop8191 else if p = 4261 then b4261 drop8191 else
  if p = 3361 then b3361 else ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_bounds {p : ℕ} (drop8191 : Bool) (hp : 2 ≤ p) (h31 : p ≠ 31) :
    1 + 1 / (p : ℚ) ≤ weight drop8191 p ∧ weight drop8191 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; cases drop8191 <;> norm_num [weight, b7, b13, b2131, b4261]
  by_cases h13 : p = 13
  · subst p; cases drop8191 <;> norm_num [weight, b13, b2131, b4261]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, b127]
  by_cases h163 : p = 163
  · subst p; norm_num [weight, b163]
  by_cases h2131 : p = 2131
  · subst p; cases drop8191 <;> norm_num [weight, b2131, b4261]
  by_cases h4261 : p = 4261
  · subst p; cases drop8191 <;> norm_num [weight, b4261]
  by_cases h3361 : p = 3361
  · subst p; norm_num [weight, b3361]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h163, if_neg h2131, if_neg h4261, if_neg h3361]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem kept_parent_cases {p c N : ℕ} {near : Finset ℕ}
    (hp : p.Prime) (hodd : p % 2 = 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hsq : ¬ c * c ∣ p + 1)
    (hl : ∀ t : ℕ, t.Prime → t ≠ 2 → t ∉ ({41} : Finset ℕ) → t ∣ p + 1 → c ≤ t)
    (hN : N + 1 ≤ 2 * c * (c + 1))
    (hforms : ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1) :
    p ∈ near ∨ N ≤ p := by
  rcases kept_parent_form (z := 41) hc hc2 hd hsq hodd hl with ⟨i, j, hij⟩ | hbig
  · have he : p = c * (2 ^ i * 41 ^ j) - 1 := by omega
    rw [he]
    exact hforms i j (he ▸ hp)
  · exact Or.inr (by omega)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 41))
    (hN2 : N + 1 ≤ c * (2 * 41 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 41) - 1).Prime → c * (2 ^ i * 41) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1 := by
  intro i j hp
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs0 i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i < i1
    · exact Or.inl (hs1 i hi hp)
    · right
      have hpow : 2 ^ i1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 41 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 41 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 41 ≤ (41 : ℕ) ^ j := Nat.le_self_pow hj0 41
    have hbig : 3 * 3 ≤ c * 41 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (41 : ℕ) ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

private theorem forms163 : ∀ i j : ℕ, (163 * (2 ^ i * 41 ^ j) - 1).Prime →
    163 * (2 ^ i * 41 ^ j) - 1 ∈ ({1303} : Finset ℕ) ∨
      26731 ≤ 163 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp

/-- Bound the leaves after removing the specified primes from the first two fibers. -/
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

private theorem forms127 : ∀ i j : ℕ, (127 * (2 ^ i * 41 ^ j) - 1).Prime →
    127 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      83311 ≤ 127 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 10) (i1 := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem forms4261 : ∀ i j : ℕ, (4261 * (2 ^ i * 41 ^ j) - 1).Prime →
    4261 * (2 ^ i * 41 ^ j) - 1 ∈ ({8521} : Finset ℕ) ∨
      136351 ≤ 4261 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms3361 : ∀ i j : ℕ, (3361 * (2 ^ i * 41 ^ j) - 1).Prime →
    3361 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      853693 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

private theorem leaves41 {L : Finset ℕ} (drop8191 : Bool)
    (hL : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41)
    (hβ : ∀ x ∈ L, 1 ≤ weight drop8191 x ∧ weight drop8191 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight drop8191 x ≤ leafCap := by
  classical
  let Q := L.filter (fun x => 41 ∣ x + 1)
  let T : Finset ℕ := {163, 3361, 41983, 53791}
  let R := Q.filter (fun x => x ∉ T)
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (2 ^ k * 41 - 1).Prime → 2 ^ k * 41 - 1 ∈ T := by
    intro k hk hk12 hp
    interval_cases k <;> first | decide | norm_num at hp
  have hsecond : ∀ k : ℕ, 1 ≤ k → k ≤ 10 → (2 ^ k * 41 ^ 2 - 1).Prime → 2 ^ k * 41 ^ 2 - 1 ∈ T := by
    intro k hk hk10 hp
    interval_cases k <;> first | decide | norm_num at hp
  have htail : ∏ x ∈ R, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ leafTail := by
    have h := zleaves_except_set (z := 41) (s := 12) (s2 := 10) (excluded := T) (by norm_num)
      (by decide) hfirst hsecond hL hf
    norm_num [leafTail] at h ⊢
    exact h
  have hQ : Q ⊆ T ∪ R := by
    intro x hx
    by_cases ht : x ∈ T
    · exact Finset.mem_union_left _ ht
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, ht⟩)
  have hR {x : ℕ} (hx : x ∈ R) : x ∈ L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hT : ∀ x ∈ T, 1 ≤ weight drop8191 x := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, b163, b3361]
  have hQheight : ∏ x ∈ Q, weight drop8191 x ≤ (∏ x ∈ T, weight drop8191 x) * ∏ x ∈ R, weight drop8191 x := by
    have hD : Disjoint T R := Finset.disjoint_left.mpr (fun x hx hr => (Finset.mem_filter.mp hr).2 hx)
    rw [← Finset.prod_union hD]
    exact Finset.prod_le_prod_of_subset_of_one_le hQ
      (fun x hx => zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => (Finset.mem_union.mp hx).elim (hT x) (fun hr => (hβ x (hR hr)).1))
  have htW : ∏ x ∈ T, weight drop8191 x = b163 * b3361 * (41984 / 41982) * (53792 / 53790) := by
    dsimp only [T]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b163, b3361]
  rw [htW] at hQheight
  unfold leafCap
  refine hQheight.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [b163, b3361]))
  exact (Finset.prod_le_prod (fun x hx => zero_le_one.trans (hβ x (hR hx)).1)
    (fun x hx => (hβ x (hR hx)).2)).trans htail

/-- The least odd prime divisor in the non-pure cofactor gives a lower
bound for a kept parent. -/
private theorem kept_parent_form_above {p c z N : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1) (hpodd : p % 2 = 1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ c → r ∣ p + 1 → N ≤ r) :
    (∃ i j : ℕ, p + 1 = c * (2 ^ i * z ^ j)) ∨ 2 * c * N ≤ p + 1 := by
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = z
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    exact Or.inl ⟨i, j, hM.trans (congrArg (fun x => c * x) hij)⟩
  · right
    push Not at hall
    obtain ⟨r, hprime, h2, hdiv, hz⟩ := hall
    have hpdiv : r ∣ p + 1 := by
      rw [hM]
      exact Dvd.dvd.mul_left hdiv c
    have hrc : r ≠ c := by
      rintro rfl
      exact hsq (by rw [hM]; exact mul_dvd_mul_left r hdiv)
    have hMeven : 2 ∣ M := by
      have hcodd := hc.eq_two_or_odd.resolve_left hc2
      have hprod : (c * M) % 2 = 0 := by rw [← hM]; omega
      rw [Nat.mul_mod, hcodd] at hprod
      simp only [one_mul, Nat.mod_mod] at hprod
      exact Nat.dvd_of_mod_eq_zero hprod
    have h2r : 2 * r ∣ M :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hprime).mpr h2.symm)
        hMeven hdiv
    calc
      2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (hr r hprime h2 hz hrc hpdiv)
      _ = c * (2 * r) := by ring
      _ ≤ c * M := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r)
      _ = p + 1 := hM.symm

private theorem supplier127_bound {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (hd : 127 ∣ p + 1) (hsq : ¬ 127 * 127 ∣ p + 1)
    (hl : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({41} : Finset ℕ) → r ∣ p + 1 → 127 ≤ r)
    (hlarge : ∀ r : ℕ, r.Prime → 127 < r → r < 329 → r ≠ 163 → ¬ r ∣ p + 1) :
    83311 ≤ p := by
  classical
  by_contra! hsmall
  have h163 : ¬ 163 ∣ p + 1 := by
    intro h163
    have heven : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
      clear * - hodd
      omega)
    have hcop : Nat.Coprime 127 163 := (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide)
    have hc2 : Nat.Coprime 2 (127 * 163) := Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)
    have hprod : 41402 ∣ p + 1 := hc2.mul_dvd_of_dvd_of_dvd heven
      (hcop.mul_dvd_of_dvd_of_dvd hd h163)
    obtain ⟨k, hk⟩ := hprod
    have hp' : p = 41401 ∨ p = 82803 := by
      clear * - hk hsmall
      omega
    rcases hp' with rfl | rfl <;> norm_num at hp
  have hr (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (hr127 : r ≠ 127)
      (hrd : r ∣ p + 1) : 329 ≤ r := by
    have h := hl r hr hr2 (Finset.notMem_singleton.mpr hr41) hrd
    by_contra! hs
    exact hlarge r hr (by omega) hs (fun he => h163 (he ▸ hrd)) hrd
  rcases kept_parent_form_above (N := 329) (by norm_num : Nat.Prime 127) (by decide)
      hd hsq hodd hr with ⟨i, j, hij⟩ | hle
  · have he : p = 127 * (2 ^ i * 41 ^ j) - 1 := by omega
    rcases forms127 i j (he ▸ hp) with hnear | hfar
    · simp at hnear
    · omega
  · omega

private theorem mersenne_bound_no8191 {β : ℕ → ℚ} (U : Finset ℕ)
    (hp : ∀ p ∈ U, p.Prime) (hf : ∀ p ∈ U, ∃ k, p + 1 = 2 ^ k)
    (hb : ∀ p ∈ U, 0 < β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hsmall : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hn : 8191 ∉ U) (hv : β 8191 = 8192 / 8190) :
    ∏ p ∈ U, β p ≤ (β 3 * β 7 * β 31 * β 127) * (32768 / 32767) := by
  have hbound := mersenne_bound_sharp β (insert 8191 U)
    (by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | hu
      · norm_num
      · exact hp p hu)
    (by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | hu
      · exact ⟨13, by decide⟩
      · exact hf p hu)
    (by
      intro p hp'
      rcases Finset.mem_insert.mp hp' with rfl | hu
      · norm_num [hv]
      · exact hb p hu)
    hsmall
  rw [Finset.prod_insert hn, hv] at hbound
  have hpos : (0 : ℚ) < 8192 / 8190 := by norm_num
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    (8192 / 8190) * ∏ p ∈ U, β p ≤
        (β 3 * β 7 * β 31 * β 127) * ((8192 / 8190) * (32768 / 32767)) := hbound
    _ = (8192 / 8190) * ((β 3 * β 7 * β 31 * β 127) * (32768 / 32767)) := by ring

private theorem excludes_missing {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn1303 : 1303 ∉ P) (drop8191 : Bool)
    (habsent : (if drop8191 then 8191 else 8521) ∉ P) : False := by
  classical
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3P, h5P, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({41} : Finset ℕ) := fun c hc hcz =>
    hzP (Finset.mem_singleton.mp hcz ▸ hc)
  have h13P : 13 ∈ P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  have h7P : 7 ∈ P := F1 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have hn31 : 31 ∉ P := fun h31 => kill_7_13_31 hP hz E h3P h5P h7P h13P h31
  obtain ⟨h2131, h4261, h3361⟩ := OMA.Erdos1052Z41Further2131.requires_2131_4261_3361
    hP hzP E hm4 hm (by omega) h127 h163 hn103 hn1303
  have hcut := (OMA.Erdos1052Z41Further2131.additional_prime_bounds
    hP hzP E hm4 hm (by omega) h127 h163 hn103).1 hn1303
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight drop8191 p ∧
      weight drop8191 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds drop8191 (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({41} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight drop8191 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight drop8191 p ≤ weight drop8191 c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hodd := hpp.eq_two_or_odd.resolve_left (hP p hp).2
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
      rcases nx7 (z := 41) (by decide) hpp hd
        (F6 7 (by decide) (by decide) (hcz 7 hc) p hp) hl with rfl | hfar
      · norm_num [weight, b7]
      · exact far_step (c := 7) (N := 181) (by decide) hfar hwp
          (by cases drop8191 <;> norm_num [weight, b7, b13, b2131, b4261])
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 2131 h2131 hd (by decide)]
      norm_num [weight, b13]
    by_cases h127' : c = 127
    · subst c
      have hfar := supplier127_bound hpp hodd hd
        (F6 127 (by norm_num) (by decide) (hcz 127 hc) p hp) hl (by
          intro r hpr hlow hhigh hr163 hrd
          have hrP := F1 r hpr (by omega) (Finset.notMem_singleton.mpr (by omega)) p hp hrd
          have h := hcut r hrP (by simp; omega)
          omega)
      exact far_step (c := 127) (N := 83311) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h163' : c = 163
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 163 (by norm_num) (by decide) (hcz 163 hc) p hp) hl (by decide)
          forms163 with hnear | hfar
      · rw [Finset.mem_singleton.mp hnear] at hp
        exact (hn1303 hp).elim
      · exact far_step (c := 163) (N := 26731) (by decide) hfar hwp (by norm_num [weight, b163])
    by_cases h2131' : c = 2131
    · subst c
      rw [F3 2131 (by norm_num) (by decide) (by decide) p hp 4261 h4261 hd (by decide)]
      norm_num [weight, b2131]
    by_cases h4261' : c = 4261
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 4261 (by norm_num) (by decide) (hcz 4261 hc) p hp) hl (by decide)
          forms4261 with hnear | hfar
      · have hpeq := Finset.mem_singleton.mp hnear
        subst p
        cases drop8191
        · exact (habsent hp).elim
        · exact far_step (c := 4261) (N := 8521) (by decide) (by decide) hwp
            (by norm_num [weight, b4261])
      · exact far_step (c := 4261) (N := 136351) (by decide) hfar hwp
          (by cases drop8191 <;> norm_num [weight, b4261])
    by_cases h3361' : c = 3361
    · subst c
      rcases kept_parent_cases hpp hodd (by norm_num) (by decide) hd
          (F6 3361 (by norm_num) (by decide) (hcz 3361 hc) p hp) hl (by decide)
          forms3361 with hnear | hfar
      · simp at hnear
      · exact far_step (c := 3361) (N := 853693) (by decide) hfar hwp (by norm_num [weight, b3361])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127', h163', h2131', h4261', h3361'])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight drop8191) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 41 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight drop8191 x ∧
      weight drop8191 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (weight drop8191 3 * weight drop8191 7 * weight drop8191 31 * weight drop8191 127) *
    ((if drop8191 then 1 else 8192 / 8190) * (32768 / 32767))
  let U := L.filter (fun x => ¬ 41 ∣ x + 1)
  have hUp : ∀ x ∈ U, x.Prime := fun x hx => (hL x (Finset.mem_filter.mp hx).1).1
  have hUf : ∀ x ∈ U, ∃ k, x + 1 = 2 ^ k := by
    intro x hx
    obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
    exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
  have hUβ : ∀ x ∈ U, 0 < weight drop8191 x ∧
      weight drop8191 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hβ x (Finset.mem_filter.mp hx).1
    exact ⟨zero_lt_one.trans_le h1, h2⟩
  have hMd : 1 ≤ weight drop8191 3 ∧ 1 ≤ weight drop8191 7 ∧
      1 ≤ weight drop8191 31 ∧ 1 ≤ weight drop8191 127 := by
    cases drop8191 <;> norm_num [weight, b7, b13, b2131, b4261, b127]
  have hM : ∏ x ∈ U, weight drop8191 x ≤ C := by
    cases drop8191
    · exact mersenne_bound_sharp _ U hUp hUf hUβ hMd
    · have hnU : 8191 ∉ U := fun h => habsent (hLP (Finset.mem_filter.mp h).1)
      have hv : weight true 8191 = 8192 / 8190 := by norm_num [weight]
      simpa [C] using mersenne_bound_no8191 U hUp hUf hUβ hMd hnU hv
  have hZ : ∏ x ∈ L.filter (fun x => 41 ∣ x + 1), weight drop8191 x ≤ leafCap := leaves41 drop8191 hL hf hβ
  have hC0 : 0 ≤ C := by cases drop8191 <;> norm_num [C, weight, b7, b13, b2131, b4261, b127]
  have hX : ∏ x ∈ L, weight drop8191 x ≤ C * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 41 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 41 ^ 32 : ℕ) : ℚ) / ((41 ^ 32 : ℕ) : ℚ)) *
      (C * leafCap) < 2 := by cases drop8191 <;> norm_num [C, weight, b7, b13, b2131, b4261, b127, leafCap, leafTail, b163, b3361]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (41 : ℕ)) (le_refl 41) he)
    hC0 (by norm_num [leafCap, leafTail, b163, b3361]) (le_refl (leafCap)) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- The large case with 1303 absent forces 8521. -/
theorem requires_8521 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn1303 : 1303 ∉ P) : 8521 ∈ P := by
  by_contra hn8521
  exact excludes_missing hP hzP E hm4 hm he h127 h163 hn103 hn1303 false hn8521

/-- The large case with 1303 absent also forces the Mersenne prime 8191. -/
theorem requires_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn1303 : 1303 ∉ P) : 8191 ∈ P := by
  by_contra hn8191
  exact excludes_missing hP hzP E hm4 hm he h127 h163 hn103 hn1303 true hn8191

/-- If 1303 is absent, the large H2 case for z = 41 forces 8521 to divide n. -/
theorem divisor_8521_of_large_h2_without_1303 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd1303 : ¬ 1303 ∣ n) :
    8521 ∣ n := by
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have he32 : 32 ≤ n.factorization 41 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
  have h8521 := requires_8521 hP hzP E h4 (by omega) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hd1303 (dvd_of_mem 1303 hp))
  exact dvd_of_mem 8521 h8521

/-- If 1303 is absent, the large H2 case for z = 41 forces 8191 to divide n. -/
theorem divisor_8191_of_large_h2_without_1303 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41)
    (he : n.factorization 41 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd1303 : ¬ 1303 ∣ n) :
    8191 ∣ n := by
  have hd163 := OMA.Erdos1052Z41Further.divisor_163_of_large_h2 h hS he h4 ha
  obtain ⟨hd127, hd103⟩ := OMA.Erdos1052Z41.divisor_127_of_large_h2 h hS he h4 ha
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 41 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 41).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have hzP : 41 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 41)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp41 : p ≠ 41) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,
      Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      fun hpz => hp41 (Finset.mem_singleton.mp hpz)⟩
  have he32 : 32 ≤ n.factorization 41 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero he)
  have h8191 := requires_8191 hP hzP E h4 (by omega) he32
    (mem_of_dvd 127 (by norm_num) (by decide) (by decide) hd127)
    (mem_of_dvd 163 (by norm_num) (by decide) (by decide) hd163)
    (fun hp => hd103 (dvd_of_mem 103 hp)) (fun hp => hd1303 (dvd_of_mem 1303 hp))
  exact dvd_of_mem 8191 h8191

end OMA.Erdos1052Z41Requires8521



namespace OMA.Erdos1052Z41Requires8521

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z41Further2131 (requires_2131_4261_3361)

/-- The simple primes outside the enlarged forced set have size at least 3289. -/
theorem additional_simple_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P)
    (hn1303 : 1303 ∉ P) :
    ∀ p ∈ P, p ∉ ({3, 5, 7, 13, 127, 163, 2131, 4261, 3361, 8191, 8521} : Finset ℕ) →
      3289 ≤ p := by
  intro p hp hpNew
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have he3 : 3 ≤ e := (by decide : 3 ≤ 32).trans he
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm he3
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  obtain ⟨h2131, h4261, h3361⟩ := requires_2131_4261_3361 hP hzP E hm4 hm he3
    h127 h163 hn103 hn1303
  have h8191 := requires_8191 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  have h8521 := requires_8521 hP hzP E hm4 hm he h127 h163 hn103 hn1303
  let S : Finset ℕ := {3, 5, 7, 13, 127, 163, 2131, 4261, 3361, 8191, 8521}
  have hS : S ⊆ P := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcap : (2 : ℚ) ≤ (1 + 1 / (3288 : ℚ)) * ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcap p hp hpNew)

end OMA.Erdos1052Z41Requires8521

namespace OMA.Erdos1052Z41FurtherSuppliers

open scoped BigOperators

private theorem power_eq_one_of_mod {q a d : ℕ}
    (h : a ^ d % q = 1 % q) : (a : ZMod q) ^ d = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mpr h

private theorem power_ne_one_of_mod {q a d : ℕ}
    (hn : a ^ d % q ≠ 1 % q) : (a : ZMod q) ^ d ≠ 1 := by
  intro h
  apply hn
  apply (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 q).mp
  simpa only [Nat.cast_pow, Nat.cast_one] using h

private theorem repeated_period {q t : ℕ} (h : (((41 : ℕ) ^ 32 % q) ^ t) % q = 1 % q) :
    ((41 : ZMod q) ^ 32) ^ t = 1 := by
  rw [← pow_mul]
  apply power_eq_one_of_mod
  rw [pow_mul, Nat.pow_mod]
  exact h

private theorem no_repeated_root {q t e : ℕ} (he : 32 ∣ e) (ht : Odd t)
    (hperiod : ((41 : ZMod q) ^ 32) ^ t = 1) (hne : (-1 : ZMod q) ≠ 1) :
    ¬ q ∣ 41 ^ e + 1 := by
  obtain ⟨j, rfl⟩ := he
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (41 ^ (32 * j) + 1) q).mpr hdiv
  push_cast at hz
  rw [pow_mul] at hz
  have hneg : ((41 : ZMod q) ^ 32) ^ j = -1 := eq_neg_of_add_eq_zero_left hz
  have hpow : ((((41 : ZMod q) ^ 32) ^ j) ^ t) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hperiod, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hpow
  exact hne hpow

private theorem no_two_root_of_five {q m : ℕ} (hm : m % 4 = 2) (hm20 : m % 20 ≠ 10)
    (ha : ((4 : ZMod q) ^ 426) ^ 5 = 1) (hb : (4 : ZMod q) ^ 426 ≠ 1) :
    ¬ q ∣ 2 ^ m + 1 := by
  intro hdiv
  have hn : ¬ 5 ∣ m / 2 := by omega
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) q).mpr hdiv
  push_cast at hz
  have hneg : (2 : ZMod q) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have htwice : m = 2 * (m / 2) := by omega
  rw [htwice, pow_mul, show (2 : ZMod q) ^ 2 = 4 by norm_num] at hneg
  have hp : (((4 : ZMod q) ^ 426) ^ (m / 2)) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg, (by decide : Even 426).neg_pow, one_pow]
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have horder : orderOf ((4 : ZMod q) ^ 426) = 5 := orderOf_eq_prime ha hb
  exact hn (horder ▸ orderOf_dvd_iff_pow_eq_one.mpr hp)

private theorem no_two_root_8191 {m : ℕ} : ¬ 8191 ∣ 2 ^ m + 1 := by
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 8191).mpr hdiv
  push_cast at hz
  have hneg : (2 : ZMod 8191) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hperiod : (2 : ZMod 8191) ^ 13 = 1 := power_eq_one_of_mod (by decide)
  have hpow : ((2 : ZMod 8191) ^ m) ^ 13 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hperiod, one_pow]
  rw [hneg, (by decide : Odd 13).neg_pow, one_pow] at hpow
  exact (by decide : (-1 : ZMod 8191) ≠ 1) hpow

private theorem no_two_root_3361 {m : ℕ} (hm : m % 4 = 2) : ¬ 3361 ∣ 2 ^ m + 1 := by
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) 3361).mpr hdiv
  push_cast at hz
  have hneg : (2 : ZMod 3361) ^ m = -1 := eq_neg_of_add_eq_zero_left hz
  have hodd : Odd (m / 2) := Nat.odd_iff.mpr (by omega)
  have hmul : 84 * (m / 2) = m * 42 := by omega
  have hpow : ((2 : ZMod 3361) ^ 84) ^ (m / 2) = 1 := by
    rw [← pow_mul, hmul, pow_mul, hneg]
    decide
  have hc : (2 : ZMod 3361) ^ 84 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hdiv : 3361 ∣ (2 : ℕ) ^ 84 + 1 := by decide
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff ((2 : ℕ) ^ 84 + 1) 3361).mpr hdiv
  rw [hc, hodd.neg_pow, one_pow] at hpow
  exact (by decide : (-1 : ZMod 3361) ≠ 1) hpow

set_option exponentiation.threshold 8192 in
/-- Neither root factor can supply these four primes when the H2 exponents satisfy these congruences. -/
theorem root_factors_excluded {m e q : ℕ} (hm : m % 4 = 2) (hm20 : m % 20 ≠ 10)
    (he : 32 ∣ e) (hq : q = 4261 ∨ q = 3361 ∨ q = 8191 ∨ q = 8521) :
    (¬ q ∣ 2 ^ m + 1) ∧ (¬ q ∣ 41 ^ e + 1) := by
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨no_two_root_of_five hm hm20 (by rw [← pow_mul]; exact power_eq_one_of_mod (by decide))
      (power_ne_one_of_mod (by decide)),
      no_repeated_root (t := 1065) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_two_root_3361 hm,
      no_repeated_root (t := 105) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_two_root_8191,
      no_repeated_root (t := 1365) he (by decide) (repeated_period (by decide)) (by decide)⟩
  · exact ⟨no_two_root_of_five hm hm20 (by rw [← pow_mul]; exact power_eq_one_of_mod (by decide))
      (power_ne_one_of_mod (by decide)),
      no_repeated_root (t := 355) he (by decide) (repeated_period (by decide)) (by decide)⟩

theorem has_simple_supplier {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (hm20 : m % 20 ≠ 10) (he : 32 ∣ e)
    (hq : q = 4261 ∨ q = 3361 ∨ q = 8191 ∨ q = 8521) (hqP : q ∈ P) :
    ∃ p ∈ P, q ∣ p + 1 := by
  have hqPr := (hP q hqP).1
  obtain ⟨h2, hz⟩ := root_factors_excluded hm hm20 he hq
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqP).mul_left (2 ^ (m + 1) * 41 ^ e)
  rw [← E] at hprod
  rcases hqPr.dvd_mul.mp hprod with hpow | hprod
  · rcases hqPr.dvd_mul.mp hpow with hpow | hpow
    · exact (h2 hpow).elim
    · exact (hz (by simpa only [Nat.add_comm] using hpow)).elim
  · exact (Prime.dvd_finsetProd_iff hqPr.prime _).mp hprod

end OMA.Erdos1052Z41FurtherSuppliers


namespace OMA.Erdos1052Z41SourceBounds

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

private theorem parent_forms {c N i0 i1 : ℕ} {near : Finset ℕ}
    (hc : 3 ≤ c) (hcodd : c % 2 = 1)
    (hN0 : N + 1 ≤ c * 2 ^ i0) (hN1 : N + 1 ≤ c * (2 ^ i1 * 41))
    (hN2 : N + 1 ≤ c * (2 * 41 ^ 2))
    (hs0 : ∀ i : ℕ, i < i0 → (c * 2 ^ i - 1).Prime → c * 2 ^ i - 1 ∈ near)
    (hs1 : ∀ i : ℕ, i < i1 → (c * (2 ^ i * 41) - 1).Prime → c * (2 ^ i * 41) - 1 ∈ near) :
    ∀ i j : ℕ, (c * (2 ^ i * 41 ^ j) - 1).Prime →
      c * (2 ^ i * 41 ^ j) - 1 ∈ near ∨ N ≤ c * (2 ^ i * 41 ^ j) - 1 := by
  intro i j hp
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, mul_one] at hp ⊢
    by_cases hi : i < i0
    · exact Or.inl (hs0 i hi hp)
    · right
      have hpow : 2 ^ i0 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN0.trans (Nat.mul_le_mul_left c hpow)
      omega
  by_cases hj1 : j = 1
  · subst j
    rw [pow_one] at hp ⊢
    by_cases hi : i < i1
    · exact Or.inl (hs1 i hi hp)
    · right
      have hpow : 2 ^ i1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have h := hN1.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_right 41 hpow))
      omega
  by_cases hi : i = 0
  · subst i
    rw [pow_zero, one_mul] at hp ⊢
    exfalso
    have hodd : (c * 41 ^ j) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hcodd]
      norm_num
    have hzj : 41 ≤ (41 : ℕ) ^ j := Nat.le_self_pow hj0 41
    have hbig : 3 * 3 ≤ c * 41 ^ j := Nat.mul_le_mul hc (le_trans (by decide) hzj)
    rcases hp.eq_two_or_odd with h2 | h2 <;> omega
  right
  have h2i : 2 ≤ (2 : ℕ) ^ i :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzj : (41 : ℕ) ^ 2 ≤ 41 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hN2.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul h2i hzj))
  omega

private theorem forms3361 : ∀ i j : ℕ, (3361 * (2 ^ i * 41 ^ j) - 1).Prime →
    3361 * (2 ^ i * 41 ^ j) - 1 ∈ (∅ : Finset ℕ) ∨
      853693 ≤ 3361 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

/-- The least odd prime divisor in the non-pure cofactor gives a lower
bound for a kept parent. -/
private theorem kept_parent_form_above {p c z N : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1) (hpodd : p % 2 = 1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ≠ c → r ∣ p + 1 → N ≤ r) :
    (∃ i j : ℕ, p + 1 = c * (2 ^ i * z ^ j)) ∨ 2 * c * N ≤ p + 1 := by
  obtain ⟨M, hM⟩ := hd
  have hM0 : M ≠ 0 := by rintro rfl; omega
  by_cases hall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ M → r = z
  · obtain ⟨i, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq hM0 hall
    exact Or.inl ⟨i, j, hM.trans (congrArg (fun x => c * x) hij)⟩
  · right
    push Not at hall
    obtain ⟨r, hprime, h2, hdiv, hz⟩ := hall
    have hpdiv : r ∣ p + 1 := by
      rw [hM]
      exact Dvd.dvd.mul_left hdiv c
    have hrc : r ≠ c := by
      rintro rfl
      exact hsq (by rw [hM]; exact mul_dvd_mul_left r hdiv)
    have hMeven : 2 ∣ M := by
      have hcodd := hc.eq_two_or_odd.resolve_left hc2
      have hprod : (c * M) % 2 = 0 := by rw [← hM]; omega
      rw [Nat.mul_mod, hcodd] at hprod
      simp only [one_mul, Nat.mod_mod] at hprod
      exact Nat.dvd_of_mod_eq_zero hprod
    have h2r : 2 * r ∣ M :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes Nat.prime_two hprime).mpr h2.symm)
        hMeven hdiv
    calc
      2 * c * N ≤ 2 * c * r := Nat.mul_le_mul_left _ (hr r hprime h2 hz hrc hpdiv)
      _ = c * (2 * r) := by ring
      _ ≤ c * M := Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) h2r)
      _ = p + 1 := hM.symm

private theorem forms8191 : ∀ i j : ℕ, (8191 * (2 ^ i * 41 ^ j) - 1).Prime →
    8191 * (2 ^ i * 41 ^ j) - 1 ∈ ({16381} : Finset ℕ) ∨
      262111 ≤ 8191 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 5) (i1 := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    omega

private theorem forms8521 : ∀ i j : ℕ, (8521 * (2 ^ i * 41 ^ j) - 1).Prime →
    8521 * (2 ^ i * 41 ^ j) - 1 ∈ ({17041} : Finset ℕ) ∨
      1397443 ≤ 8521 * (2 ^ i * 41 ^ j) - 1 := by
  apply parent_forms (i0 := 8) (i1 := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi hp
    interval_cases i <;> first | decide | norm_num at hp
  · intro i hi hp
    interval_cases i <;> norm_num at hp

/-- A simple source of 3361, 8191 or 8521 is large, apart from the first two listed sources. -/
theorem source_shapes {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 41 ∉ P)
    (E : (2 ^ m + 1) * (1 + 41 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 41 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h163 : 163 ∈ P) (hn103 : 103 ∉ P) (hn1303 : 1303 ∉ P)
    (hp : p ∈ P) (hq : q = 3361 ∨ q = 8191 ∨ q = 8521) (hd : q ∣ p + 1) :
    (q = 3361 → 853693 ≤ p) ∧ (q = 8191 → p = 16381 ∨ 262111 ≤ p) ∧
      (q = 8521 → p = 17041 ∨ 1397443 ≤ p) := by
  have hz : Nat.Prime 41 := by norm_num
  obtain ⟨h3, h5, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 41 ^ e → c ∈ ({41} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inl rfl)) hP hzP E hm4 hm (by omega)
  obtain ⟨h2131, _, _⟩ := OMA.Erdos1052Z41Further2131.requires_2131_4261_3361
    hP hzP E hm4 hm (by omega) h127 h163 hn103 hn1303
  have cutoff := OMA.Erdos1052Z41Requires8521.additional_simple_prime_bound
    hP hzP E hm4 hm he h127 h163 hn103 hn1303
  have hqsize : 3361 ≤ q := by rcases hq with rfl | rfl | rfl <;> decide
  have hpsize := hqsize.trans (Nat.le_of_dvd (Nat.succ_pos p) hd)
  have hpP := (hP p hp).1
  have hodd := hpP.eq_two_or_odd.resolve_left (hP p hp).2
  have hqP : q.Prime := by rcases hq with rfl | rfl | rfl <;> norm_num
  have hq2 : q ≠ 2 := by omega
  have hq41 : q ∉ ({41} : Finset ℕ) := by simp; omega
  have hr (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr41 : r ≠ 41) (_hrq : r ≠ q)
      (hrd : r ∣ p + 1) : 127 ≤ r := by
    by_contra! hlt
    have hrP := F1 r hr hr2 (Finset.notMem_singleton.mpr hr41) p hp hrd
    have h : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 := by
      by_contra! hnot
      have hcut := cutoff r hrP (by simp; omega)
      omega
    rcases h with rfl | rfl | rfl | rfl
    · have h := h3src p hp hrd
      omega
    · exact h5no p hp hrd
    · have h := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      omega
    · have h := F3 13 (by decide) (by decide) (by decide) p hp 2131 h2131 hrd (by decide)
      omega
  have hshape := kept_parent_form_above (N := 127) hqP hq2 hd (F6 q hqP hq2 hq41 p hp) hodd hr
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst q
    rcases hshape with ⟨i, j, heq⟩ | hlarge
    · have hpEq : p = 3361 * (2 ^ i * 41 ^ j) - 1 := by rw [← heq, Nat.add_sub_cancel]
      rw [hpEq]
      exact (forms3361 i j (hpEq ▸ hpP)).resolve_left (by simp)
    · clear * - hlarge
      omega
  · intro h
    subst q
    rcases hshape with ⟨i, j, heq⟩ | hlarge
    · have hpEq : p = 8191 * (2 ^ i * 41 ^ j) - 1 := by rw [← heq, Nat.add_sub_cancel]
      rw [hpEq]
      simpa only [Finset.mem_singleton] using forms8191 i j (hpEq ▸ hpP)
    · right
      clear * - hlarge
      omega
  · intro h
    subst q
    rcases hshape with ⟨i, j, heq⟩ | hlarge
    · have hpEq : p = 8521 * (2 ^ i * 41 ^ j) - 1 := by rw [← heq, Nat.add_sub_cancel]
      rw [hpEq]
      simpa only [Finset.mem_singleton] using forms8521 i j (hpEq ▸ hpP)
    · right
      clear * - hlarge
      omega

end OMA.Erdos1052Z41SourceBounds

