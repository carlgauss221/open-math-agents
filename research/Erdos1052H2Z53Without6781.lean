import Erdos1052H2Z53FurtherDivisors
import Erdos1052H2Z23BothExtensions

/-!
# The large Erdős 1052 branch with 3391 and 8191

The branch forces at least one of 13567, 16381 and 27127.
The first two primes together give a stronger lower bound on all other simple primes.
-/

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem not_prime_of_factor {p d : ℕ} (hd : d ∣ p) (h1 : 1 < d)
    (hlt : d < p) (hp : p.Prime) : False := by
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private def leafExceptions : Finset ℕ := {211, 3391, 13567, 1438207}

private theorem small_leaf_values_1 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 20)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 13) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 163) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 29) (by decide) (by decide) (by decide) hp).elim

private theorem small_leaf_values_2 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 14)
    (hp : (2 ^ k * 53 ^ 2 - 1).Prime) : 2 ^ k * 53 ^ 2 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 41) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 167) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 2999) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim

private theorem small_leaf_values_3 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 9)
    (hp : (2 ^ k * 53 ^ 3 - 1).Prime) : 2 ^ k * 53 ^ 3 - 1 ∈ leafExceptions := by
  interval_cases k
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 29) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3061) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim

private theorem shifted_fiber_bound {u s : ℕ} {R : Finset ℕ} (hu : 3 ≤ 2 ^ s * u)
    (hR : ∀ x ∈ R, ∃ k, s < k ∧ x + 1 = 2 ^ k * u) :
    ∏ x ∈ R, ratio x ≤ (((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2)) := by
  refine fiber_bound hu R ?_
  intro x hx
  obtain ⟨k, hsk, he⟩ := hR x hx
  refine ⟨k - s, by omega, ?_⟩
  rw [he, ← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem split_product (β : ℕ → ℚ) {T D : Finset ℕ}
    (hT : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ D, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ D, β p) * ∏ p ∈ T.filter (fun p => p ∉ D), ratio p := by
  classical
  let R := T.filter (fun p => p ∉ D)
  have hsub : T ⊆ D ∪ R := by
    intro p hp
    by_cases hd : p ∈ D
    · exact Finset.mem_union_left _ hd
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hd⟩)
  have hr (p : ℕ) (hp : p ∈ R) : p ∈ T := (Finset.mem_filter.mp hp).1
  have hd : Disjoint D R := Finset.disjoint_left.mpr (fun _ hp hR => (Finset.mem_filter.mp hR).2 hp)
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
    (fun p hp => zero_le_one.trans (hT p hp).1) (fun p hp _ => by
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hD p hp
      · exact (hT p (hr p hp)).1)
  rw [Finset.prod_union hd] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun p hp => zero_le_one.trans (hT p (hr p hp)).1)
      (fun p hp => (hT p (hr p hp)).2))
    (Finset.prod_nonneg (fun p hp => zero_le_one.trans (hD p hp))))

private def leafTail : ℚ :=
  (55574528 / 55574526) * ((46022656 / 46022654) *
    ((76225024 / 76225022) * (53 ^ 4 / (53 ^ 4 - 3))))

/-- Bound leaves outside the named finite exceptions by separating their
first three 53-adic exponent fibers. -/
private theorem leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 4
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 4)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ leafExceptions) (hpos : 3 ≤ 2 ^ s * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 53 ^ j : ℕ) : ℚ) / (((2 ^ s * 53 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 4 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 53 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 20) (by decide) (fun _ => small_leaf_values_1) (by decide)
  have h2 := hL (j := 2) (s := 14) (by decide) (fun _ => small_leaf_values_2) (by decide)
  have h3 := hL (j := 3) (s := 9) (by decide) (fun _ => small_leaf_values_3) (by decide)
  have h4 : ∏ x ∈ D 4, ratio x ≤ (53 : ℚ) ^ 4 / ((53 : ℚ) ^ 4 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 4 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 4 = 4 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le

  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4
  have h34 := mul_le_mul h3 h4 (hn 4) (by norm_num)
  have h234 := mul_le_mul h2 h34 (mul_nonneg (hn 3) (hn 4)) (by norm_num)
  have h := mul_le_mul h1 h234 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (hn 4))) (by norm_num)
  norm_num [leafTail] at h ⊢
  exact h

private theorem leaf_cap_for_weight (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ leafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptions, β p) * leafTail := by
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ leafExceptions)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := leaf_tail_bound (fun p hp => (hTp p (hr p hp)).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => by
    obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := p + 1) (z := 53) (by omega) (hf p (hr p hp)).2
    have hpodd := (hTp p (hr p hp)).1.odd_of_ne_two (hTp p (hr p hp)).2
    have hkp : 1 ≤ k := by
      by_contra! hk
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at he
      have hodd : Odd (53 ^ j) := Odd.pow (by decide : Odd (53 : ℕ))
      rw [← he] at hodd
      rcases hpodd with ⟨u, hu⟩
      rcases hodd with ⟨v, hv⟩
      omega
    have hjp : 1 ≤ j := by
      by_contra! hj
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at he
      have hd := (hf p (hr p hp)).1
      rw [he] at hd
      have h53 : Nat.Prime 53 := by norm_num
      exact (by decide : ¬ (53 : ℕ) = 2)
        ((Nat.prime_dvd_prime_iff_eq h53 Nat.prime_two).mp (h53.dvd_of_dvd_pow hd))
    exact ⟨k, j, hkp, hjp, he⟩)

  exact (split_product β hβ hD).trans
    (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))


private def b13 : ℚ := (14 / 13) * ratio 43783
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * ratio 430783
private def b421 : ℚ := (422 / 421) * ratio 43783
private def b211 : ℚ := (212 / 211) * b421
private def b3391 : ℚ := (3392 / 3391) * ratio 128857
private def b8191 : ℚ := (8192 / 8191) * ratio 262111

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 421 then b421 else if p = 211 then b211 else
    if p = 3391 then b3391 else if p = 8191 then b8191 else if p = 13567 then 1 else ratio p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h13567 : p ≠ 13567) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight, ratio]
  by_cases h5 : p = 5
  · subst p; norm_num [weight, ratio]
  by_cases h7 : p = 7
  · subst p; norm_num [weight, ratio, b7, b13]
  by_cases h13 : p = 13
  · subst p; norm_num [weight, ratio, b13]
  by_cases h127 : p = 127
  · subst p; norm_num [weight, ratio, b127]
  by_cases h421 : p = 421
  · subst p; norm_num [weight, ratio, b421]
  by_cases h211 : p = 211
  · subst p; norm_num [weight, ratio, b211, b421]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weight, ratio, b3391]
  by_cases h8191 : p = 8191
  · subst p; norm_num [weight, ratio, b8191]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h421, if_neg h211, if_neg h3391, if_neg h8191, if_neg h13567]
  exact ⟨one_add_le_B hp, le_rfl⟩

/-- Once 6781 and 27127 are absent, a simple source of 3391 is at least 128857. -/
theorem supplier_3391_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hn6781 : 6781 ∉ P) (hn27127 : 27127 ∉ P)
    (hp : p ∈ P) (hd : 3391 ∣ p + 1) : 128857 ≤ p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := hd
  have hklo : 1 ≤ k := by omega
  have hmul : 3391 * k < 3391 * 38 := by rw [← hk]; exact Nat.succ_lt_succ hlt
  have hkhi : k < 38 := Nat.lt_of_mul_lt_mul_left hmul
  have hpEq : p = 3391 * k - 1 := by rw [← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP (show Nat.Prime 53 by norm_num) (by decide) E hm4
  have hn3 : ¬ 3 ∣ p + 1 := fun h => by have := h3src p hp h; omega
  have hn5 := h5no p hp
  have h6781 : p ≠ 6781 := fun h => hn6781 (h ▸ hp)
  have h27127 : p ≠ 27127 := fun h => hn27127 (h ▸ hp)
  rw [hpEq] at hPr hn3 hn5 h6781 h27127
  interval_cases k
  all_goals try norm_num at hPr
  all_goals try norm_num at hn3
  all_goals try norm_num at hn5
  all_goals try norm_num at h6781
  all_goals norm_num at h27127

/-- The branch with 3391 and 8191 forces 13567, 16381 or 27127. -/
theorem mem_13567_or_16381_or_27127_of_mem_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P) :
    13567 ∈ P ∨ 16381 ∈ P ∨ 27127 ∈ P := by
  classical
  by_contra! hno
  obtain ⟨hn13567, hn16381, hn27127⟩ := hno
  have he3 : 3 ≤ e := by omega
  have hn6781 : 6781 ∉ P := fun h =>
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h h8191P
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ratio p :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ratio c →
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
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weight, b7, b13]
    by_cases h13 : c = 13
    · subst c
      rcases supplier_13_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 13) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b13, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weight, b211, b421]
    by_cases h421 : c = 421
    · subst c
      have hfar : 43783 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar <;> omega
      exact far_step (c := 421) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b421, ratio])
    by_cases h3391 : c = 3391
    · subst c
      have hfar := supplier_3391_lower hP E hm4 hn6781 hn27127 hp hd
      exact far_step (c := 3391) (N := 128857) (by decide) hfar hwp (by norm_num [weight, b3391, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rcases BranchSupplierCutoffs.supplier_8191_eq_or_large hP E hm4 hp hd with rfl | hfar
      · exact (hn16381 hp).elim
      · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp (by norm_num [weight, b8191, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weight, h3, h5, h7, h13, h31, h127, h211, h421, h3391, h8191, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight x ∧ weight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weight p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ C := by
    apply mersenne_product_sharp weight
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [weight, ratio, b7, b13, b127, b8191]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight, ratio, b211, b421, b3391]
  have hC0 : 0 ≤ C := by
    norm_num [C, mersenneExceptions, Finset.prod_insert, weight, ratio, b7, b13, b127, b8191]
  have hD0 : 0 ≤ D := by
    norm_num [D, leafExceptions, Finset.prod_insert, weight, ratio, b211, b421, b3391, leafTail]
  have hX : ∏ x ∈ L, weight x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, Finset.prod_insert, weight, ratio, b7, b13,
      b127, b8191, b211, b421, b3391, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))


/-- The simple primes known in the branch with 3391 and 8191. -/
def core8191 : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 8191}

private theorem core_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P) :
    core8191 ⊆ P := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  intro p hp
  simp only [core8191, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Bounds on any further simple prime under several extensions of the core. -/
theorem cutoffs_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P) :
    (∀ p ∈ P, p ∉ core8191 → 6971 ≤ p) ∧
    (13567 ∈ P → ∀ p ∈ P, p ∉ insert 13567 core8191 → 14337 ≤ p) ∧
    (16381 ∈ P → ∀ p ∈ P, p ∉ insert 16381 core8191 → 12134 ≤ p) ∧
    (13567 ∈ P → 16381 ∈ P → ∀ p ∈ P, p ∉ insert 13567 (insert 16381 core8191) → 114877 ≤ p) ∧
    (13567 ∈ P → 16381 ∈ P → 131071 ∈ P →
      ∀ p ∈ P, p ∉ insert 131071 (insert 13567 (insert 16381 core8191)) → 929770 ≤ p) := by
  have hS := core_subset hP hzP E hm4 hm he h127 h421 h3391 h8191
  have solve {S : Finset ℕ} {b : ℕ} (hSP : S ⊆ P)
      (hnum : (2 : ℚ) ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
      ∀ p ∈ P, p ∉ S → b + 1 ≤ p :=
    fun p hp hn => Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hSP hnum p hp hn)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact solve (b := 6970) hS (by norm_num [core8191, Finset.prod_insert])
  · intro h
    exact solve (b := 14336) (Finset.insert_subset h hS)
      (by norm_num [core8191, Finset.prod_insert])
  · intro h
    exact solve (b := 12133) (Finset.insert_subset h hS)
      (by norm_num [core8191, Finset.prod_insert])
  · intro h1 h2
    exact solve (b := 114876) (Finset.insert_subset h1 (Finset.insert_subset h2 hS))
      (by norm_num [core8191, Finset.prod_insert])
  · intro h1 h2 h3
    exact solve (b := 929769) (Finset.insert_subset h3 (Finset.insert_subset h1 (Finset.insert_subset h2 hS)))
      (by norm_num [core8191, Finset.prod_insert])

private theorem dvd_of_mem_prime_filter {n p : ℕ}
    (hp : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))) :
    p ∣ n :=
  (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1

private theorem mem_prime_filter_of_dvd {n p : ℕ} (hn : n ≠ 0) (hprime : p.Prime)
    (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
    p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hprime, hpd, hn⟩⟩,
    Finset.notMem_singleton.mpr hp53⟩

/-- The large H2 branch with 3391 and 8191 contains one of three further divisors. -/
theorem large_h2_8191_further_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) :
    13567 ∣ n ∨ 16381 ∣ n ∨ 27127 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hpd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have hp := mem_13567_or_16381_or_27127_of_mem_8191 hP hzP E h4 ha22 he4 h127 h421 h3391 h8191
  exact Or.imp dvd_of_mem_prime_filter (Or.imp dvd_of_mem_prime_filter dvd_of_mem_prime_filter) hp

/-- Exclusions when both 13567 and 16381 occur in the branch. -/
theorem forbidden_extensions {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h13567 : 13567 ∈ P) (h16381 : 16381 ∈ P) :
    27127 ∉ P ∧ 43783 ∉ P ∧ 53887 ∉ P ∧ ¬(131071 ∈ P ∧ 524287 ∈ P) := by
  have hcut := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).2.2.2
  have hbound := hcut.1 h13567 h16381
  exact ⟨fun h => (by decide : ¬ 114877 ≤ 27127) (hbound 27127 h (by decide)),
    fun h => (by decide : ¬ 114877 ≤ 43783) (hbound 43783 h (by decide)),
    fun h => (by decide : ¬ 114877 ≤ 53887) (hbound 53887 h (by decide)),
    fun ⟨h1, h2⟩ => (by decide : ¬ 929770 ≤ 524287)
      (hcut.2 h13567 h16381 h1 524287 h2 (by decide))⟩

set_option maxHeartbeats 2000000 in
private theorem small_multiplier_shape {m e p k c : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hp : p ∈ P) (hc : 422 < c) (hcOdd : ¬ 2 ∣ c)
    (hk : p + 1 = c * k) (hlim : k < 842) :
    ∃ i j a b : ℕ, 1 ≤ i ∧ i ≤ 9 ∧ j ≤ 1 ∧ a ≤ 1 ∧ b ≤ 1 ∧
      k = 2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b := by
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  have hpodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨l, hl⟩ := hpodd
    exact ⟨l + 1, by omega⟩
  have h2 := (Nat.prime_two.dvd_mul.mp (hk ▸ h2p)).resolve_left hcOdd
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hS := core_subset hP hzP E hm4 hm he h127 h421 h3391 h8191
  have hcut := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).1
  have h13 := hS (by decide : 13 ∈ core8191)
  let T : Finset ℕ := {2, 53, 13, 127}
  have hsub : k.primeFactors ⊆ T := by
    intro q hq
    by_contra hqT
    obtain ⟨hqpr, hqk, _⟩ := Nat.mem_primeFactors.mp hq
    have hq2 : q ≠ 2 := fun h => hqT (by simp [T, h])
    have hq53 : q ≠ 53 := fun h => hqT (by simp [T, h])
    have hq13 : q ≠ 13 := fun h => hqT (by simp [T, h])
    have hq127 : q ≠ 127 := fun h => hqT (by simp [T, h])
    have hqd : q ∣ p + 1 := hk.symm ▸ hqk.mul_left c
    have hqP := F1 q hqpr hq2 (Finset.notMem_singleton.mpr hq53) p hp hqd
    have hsmall := Nat.le_of_dvd hkpos ((hqpr.odd_of_ne_two hq2).coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hqk)
    have hqS : q ∈ core8191 := by
      by_contra! h
      have hmin := hcut q hqP h
      clear * - hmin hlim hsmall
      omega
    have hqcase : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 211 := by
      simp only [core8191, Finset.mem_insert, Finset.mem_singleton] at hqS
      clear * - hqS hq13 hq127 hlim hsmall
      omega
    rcases hqcase with rfl | rfl | rfl | rfl
    · have heq := h3src p hp hqd
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5 + 1) (by omega : 5 + 1 < c)) (heq ▸ (show c ∣ p + 1 from ⟨k, hk⟩))
    · exact h5no p hp hqd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hqd (by decide)
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 13 + 1) (by omega : 13 + 1 < c)) (heq ▸ (show c ∣ p + 1 from ⟨k, hk⟩))
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hqd (by decide)
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 421 + 1) (by omega : 421 + 1 < c)) (heq ▸ (show c ∣ p + 1 from ⟨k, hk⟩))
  have fac_one (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hb
    have hpow := (hq.pow_dvd_iff_le_factorization hk0).mpr (show 2 ≤ k.factorization q by omega)
    have hmul : q * q ∣ k := by simpa only [pow_two] using hpow
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp (hk.symm ▸ hmul.mul_left c)
  have hi : k.factorization 2 ≤ 9 := by
    by_contra! hb
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mpr (show 10 ≤ k.factorization 2 by omega)
    exact (not_le_of_gt hlim) ((by decide : 842 ≤ 2 ^ 10).trans (Nat.le_of_dvd hkpos hd))
  have hj : k.factorization 53 ≤ 1 := by
    by_contra! hb
    have hd := (hz.pow_dvd_iff_le_factorization hk0).mpr (show 2 ≤ k.factorization 53 by omega)
    exact (not_le_of_gt hlim) ((by decide : 842 ≤ 53 ^ 2).trans (Nat.le_of_dvd hkpos hd))
  refine ⟨k.factorization 2, k.factorization 53, k.factorization 13, k.factorization 127,
    (Nat.prime_two.dvd_iff_one_le_factorization hk0).mp h2, hi, hj,
    fac_one 13 (by norm_num) (by decide) (by decide),
    fac_one 127 (by norm_num) (by decide) (by decide), ?_⟩
  calc
    k = ∏ q ∈ k.primeFactors, q ^ k.factorization q := Nat.prod_primeFactors_pow_factorization hk0
    _ = ∏ q ∈ T, q ^ k.factorization q := by
      apply Finset.prod_subset hsub
      intro q _ hq
      have hq0 : k.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hq
      simp [hq0]
    _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]

set_option maxHeartbeats 2000000 in
/-- Every simple source of 3391 other than 27127 is at least 1736191 in this branch. -/
theorem supplier_3391_eq_or_ge_1736191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hp : p ∈ P) (hd : 3391 ∣ p + 1) : p = 27127 ∨ 1736191 ≤ p := by
  by_cases hbig : 1736191 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 512 := by clear * - hk hbig; omega
  have hfac := small_multiplier_shape hP hzP E hm4 hm he h127 h421 h3391 h8191
    hp (by decide) (by decide) hk (by omega : k < 842)
  have hn6781 : 6781 ∉ P := fun h =>
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he h127 h421 h3391 h h8191
  have hp6781 : p ≠ 6781 := fun h => hn6781 (h ▸ hp)
  obtain ⟨i, j, a, b, hi1, hi8, hj1, ha1, hb1, rfl⟩ := hfac
  have hpEq : p = 3391 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 := by omega
  have hpPr := (hP p hp).1
  rw [hpEq] at hpPr hp6781 ⊢
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals try norm_num at hpPr
  all_goals try norm_num at hp6781
  all_goals decide

set_option maxHeartbeats 2000000 in
/-- The first small multipliers for a simple source of 27127 all give a composite. -/
theorem supplier_27127_ge_22840933 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hp : p ∈ P) (hd : 27127 ∣ p + 1) : 22840933 ≤ p := by
  by_contra! hbig
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 842 := by clear * - hk hbig; omega
  obtain ⟨i, j, a, b, hi1, hi9, hj1, ha1, hb1, rfl⟩ :=
    small_multiplier_shape hP hzP E hm4 hm he h127 h421 h3391 h8191 hp
      (by decide) (by decide) hk hlim
  have hpEq : p = 27127 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 := by omega
  have hpPr := (hP p hp).1
  rw [hpEq] at hpPr
  clear * - hpPr hlim hi1 hi9 hj1 ha1 hb1
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  · exact not_prime_of_factor (d := 227) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 163) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 463) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 29) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 101) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 31) (by decide) (by decide) (by decide) hpPr


private theorem no_pow_add_one_dvd_27127 {a d : ℕ} (hodd : Odd d)
    (h : a ^ d % 27127 = 1) (i : ℕ) : ¬ 27127 ∣ a ^ i + 1 := by
  have ha : (a : ZMod 27127) ^ d = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 27127).mpr h
  intro hdiv
  have hz := (ZMod.natCast_eq_zero_iff (a ^ i + 1) 27127).mpr hdiv
  push_cast at hz
  have hneg : (a : ZMod 27127) ^ i = -1 := eq_neg_of_add_eq_zero_left hz
  have hone : ((a : ZMod 27127) ^ i) ^ d = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
  rw [hneg, hodd.neg_pow, one_pow] at hone
  exact (by decide : (-1 : ZMod 27127) ≠ 1) hone

/-- When 27127 is present in the large 8191 branch, there is exactly one simple source. -/
theorem unique_supplier_27127 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (h27127 : 27127 ∈ P) : ∃! p, p ∈ P ∧ 27127 ∣ p + 1 ∧ 22840933 ≤ p := by
  have hq : Nat.Prime 27127 := by norm_num
  have hz : Nat.Prime 53 := by norm_num
  have hodd : Odd (13563 : ℕ) := ⟨6781, by decide⟩
  have h2 := no_pow_add_one_dvd_27127 (a := 2) hodd (by decide +kernel) m
  have h53 := no_pow_add_one_dvd_27127 (a := 53) hodd (by decide +kernel) e
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h27127).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  have hsimple : 27127 ∣ ∏ p ∈ P, (p + 1) := by
    rcases hq.dvd_mul.mp hprod with hpow | hs
    · rcases hq.dvd_mul.mp hpow with hpow | hpow
      · exact (h2 hpow).elim
      · exact (h53 (by simpa only [Nat.add_comm] using hpow)).elim
    · exact hs
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hsimple
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  refine ⟨p, ⟨hp, hdp, supplier_27127_ge_22840933 hP hzP E hm4 hm he
    h127 h421 h3391 h8191 hp hdp⟩, ?_⟩
  intro r hr
  exact F3 27127 hq (by decide) (by decide) r hr.1 p hp hr.2.1 hdp

/-- A simple prime supplying 131071 in the large 8191 branch is at least 4194271. -/
theorem supplier_131071_ge_4194271 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hp : p ∈ P) (hd : 131071 ∣ p + 1) : 4194271 ≤ p := by
  by_contra! hbig
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 32 := by clear * - hk hbig; omega
  obtain ⟨i, j, a, b, hi1, hi9, hj1, ha1, hb1, rfl⟩ :=
    small_multiplier_shape hP hzP E hm4 hm he h127 h421 h3391 h8191 hp
      (by decide) (by decide) hk (by omega)
  have hpEq : p = 131071 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 := by omega
  have hpPr := (hP p hp).1
  rw [hpEq] at hpPr
  clear * - hpPr hlim hi1 hi9 hj1 ha1 hb1
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  · exact not_prime_of_factor (d := 11) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 13) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr

private def b27127 : ℚ := (27128 / 27127) * ratio 22840933

private def b3391Near : ℚ := (3392 / 3391) * b27127

private def b421Min : ℚ := (422 / 421) * ratio 53887

private def b211Min : ℚ := (212 / 211) * b421Min

private def b131071 : ℚ := (131072 / 131071) * ratio 4194271

private def excludedMersenne (drop131071 : Bool) : ℕ :=
  if drop131071 then 131071 else 524287

private def weight27127 (drop131071 : Bool) (p : ℕ) : ℚ :=
  if p = 3391 then b3391Near else if p = 27127 then b27127 else
    if p = 211 then b211Min else if p = 421 then b421Min else
    if p = 131071 then (if drop131071 then 1 else b131071) else
    if p = 524287 then (if drop131071 then ratio p else 1) else weight p

private theorem weight27127_bounds {drop131071 : Bool} {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h13567 : p ≠ 13567) (hmer : p ≠ excludedMersenne drop131071) :
    1 + 1 / (p : ℚ) ≤ weight27127 drop131071 p ∧ weight27127 drop131071 p ≤ ratio p := by
  by_cases h3391 : p = 3391
  · subst p; norm_num [weight27127, ratio, b3391Near, b27127]
  by_cases h27127 : p = 27127
  · subst p; norm_num [weight27127, ratio, b27127]
  by_cases h211 : p = 211
  · subst p; norm_num [weight27127, ratio, b211Min, b421Min]
  by_cases h421 : p = 421
  · subst p; norm_num [weight27127, ratio, b421Min]
  by_cases h131071 : p = 131071
  · subst p
    cases drop131071 <;> norm_num [excludedMersenne, weight27127, b131071, ratio] at *
  by_cases h524287 : p = 524287
  · subst p
    cases drop131071 <;> norm_num [excludedMersenne, weight27127, ratio] at *
  simpa only [weight27127, if_neg h3391, if_neg h27127, if_neg h211, if_neg h421, if_neg h131071, if_neg h524287]
    using weight_bounds hp h31 h13567

/-- With 13567 and 16381 absent, neither of the two Mersenne primes can be omitted. -/
private theorem mem_mersenne_without_13567_16381 {drop131071 : Bool} {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (hn13567 : 13567 ∉ P) (hn16381 : 16381 ∉ P) : excludedMersenne drop131071 ∈ P := by
  classical
  by_contra! hnmer
  have h27127P := ((mem_13567_or_16381_or_27127_of_mem_8191 hP hzP E hm4 hm he
    h127P h421P h3391P h8191P).resolve_left hn13567).resolve_left hn16381
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight27127 drop131071 p ∧ weight27127 drop131071 p ≤ ratio p :=
    fun p hp => weight27127_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
      (fun h => hnmer (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight27127 drop131071 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weight27127 drop131071 p ≤ weight27127 drop131071 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight27127, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weight27127, weight, b7, b13]
    by_cases h13 : c = 13
    · subst c
      rcases supplier_13_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 13) (N := 43783) (by decide) hfar hwp (by norm_num [weight27127, weight, b13, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weight27127, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weight27127, weight, b211Min, b421Min]
    by_cases h421 : c = 421
    · subst c
      have hfar : 53887 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
        · exact ((by decide : ¬ (421 : ℕ) ≤ 13)
            (hmin 13 (by norm_num) (by decide) (by decide) (by decide))).elim
        · exact hfar
      exact far_step (c := 421) (N := 53887) (by decide) hfar hwp
        (by norm_num [weight27127, b421Min, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 27127 h27127P hd (by decide)]
      norm_num [weight27127, weight, b3391Near]
    by_cases h27127 : c = 27127
    · subst c
      have hfar := supplier_27127_ge_22840933 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 27127) (N := 22840933) (by decide) hfar hwp
        (by norm_num [weight27127, weight, b27127, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rcases BranchSupplierCutoffs.supplier_8191_eq_or_large hP E hm4 hp hd with rfl | hfar
      · exact (hn16381 hp).elim
      · exact far_step (c := 8191) (N := 262111) (by decide) hfar hwp (by norm_num [weight27127, weight, b8191, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    by_cases h131071 : c = 131071
    · subst c
      cases drop131071
      · have hfar := supplier_131071_ge_4194271 hP hzP E hm4 hm he3
          h127P h421P h3391P h8191P hp hd
        exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
          (by norm_num [weight27127, b131071, ratio])
      · exact (hnmer hc).elim
    by_cases h524287 : c = 524287
    · subst c
      cases drop131071
      · exact (hnmer hc).elim
      · exact (hne (by norm_num [weight27127])).elim
    exact (hne (by simp [weight27127, weight, h3391, h27127, h131071, h524287,
      h3, h5, h7, h13, h31, h127, h211, h421, h8191, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weight27127 drop131071) hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight27127 drop131071 x ∧ weight27127 drop131071 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weight27127 drop131071 p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weight27127 drop131071 p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight27127 drop131071 x ≤ C := by
    apply mersenne_product_sharp (weight27127 drop131071)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases drop131071 <;> norm_num [weight27127, weight, ratio, b7, b13, b127, b8191, b131071]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight27127 drop131071 x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num [weight27127, weight, ratio, b211Min, b421Min, b3391Near, b27127]
  have hC0 : 0 ≤ C := by
    cases drop131071 <;> norm_num [C, mersenneExceptions, Finset.prod_insert, weight27127, weight, ratio, b7, b13, b127, b8191, b131071]
  have hD0 : 0 ≤ D := by
    norm_num [D, leafExceptions, Finset.prod_insert, weight27127, weight, ratio, b211Min, b421Min, b3391Near, b27127, leafTail]
  have hX : ∏ x ∈ L, weight27127 drop131071 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    cases drop131071 <;> norm_num [C, D, mersenneExceptions, leafExceptions, Finset.prod_insert, weight27127, weight, ratio, b7, b13,
      b127, b8191, b211Min, b421Min, b3391Near, b27127, b131071, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- In the large 8191 branch with 13567 and 16381 absent, 131071 and 524287 divide the original integer. -/
theorem large_h2_8191_requires_both_mersenne {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hn13567 : ¬ 13567 ∣ n) (hn16381 : ¬ 16381 ∣ n) : 131071 ∣ n ∧ 524287 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hpd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have hp (drop : Bool) := mem_mersenne_without_13567_16381 (drop131071 := drop) hP hzP E h4 ha22 he4 h127 h421 h3391 h8191
    (fun h => hn13567 (dvd_of_mem_prime_filter h)) (fun h => hn16381 (dvd_of_mem_prime_filter h))
  exact ⟨dvd_of_mem_prime_filter (hp true), dvd_of_mem_prime_filter (hp false)⟩

private def b3391Far : ℚ := (3392 / 3391) * ratio 27127

private def b13567 : ℚ := (13568 / 13567) * ratio 46019263

private def weightNo8191 (p : ℕ) : ℚ :=
  if p = 8191 then 1 else if p = 3391 then b3391Far else
    if p = 421 then b421Min else if p = 211 then b211Min else
    if p = 13567 then b13567 else weight p

private theorem weightNo8191_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightNo8191 p ∧ weightNo8191 p ≤ ratio p := by
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightNo8191, ratio, b3391Far]
  by_cases h421 : p = 421
  · subst p; norm_num [weightNo8191, ratio, b421Min]
  by_cases h211 : p = 211
  · subst p; norm_num [weightNo8191, ratio, b211Min, b421Min]
  by_cases h13567 : p = 13567
  · subst p; norm_num [weightNo8191, ratio, b13567]
  simpa only [weightNo8191, if_neg h8191, if_neg h3391, if_neg h421, if_neg h211, if_neg h13567]
    using weight_bounds hp h31 h13567

set_option maxHeartbeats 3500000 in
/-- A large solution containing 3391 contains 6781 or 8191. The bound allows 13567. -/
theorem mem_6781_or_8191_of_mem_3391 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) : 6781 ∈ P ∨ 8191 ∈ P := by
  classical
  by_contra! hno
  obtain ⟨hn6781, hn8191⟩ := hno
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightNo8191 p ∧ weightNo8191 p ≤ ratio p :=
    fun p hp => weightNo8191_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightNo8191 c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightNo8191 p ≤ weightNo8191 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hpPrime := (hP p hp).1
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightNo8191, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightNo8191, weight, b7, b13]
    by_cases h13 : c = 13
    · subst c
      rcases supplier_13_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 13) (N := 43783) (by decide) hfar hwp
          (by norm_num [weightNo8191, weight, b13, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [weightNo8191, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightNo8191, weight, b211Min, b421Min]
    by_cases h421 : c = 421
    · subst c
      have hfar : 53887 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
        · exact ((by decide : ¬ (421 : ℕ) ≤ 13)
            (hmin 13 (by norm_num) (by decide) (by decide) (by decide))).elim
        · exact hfar
      exact far_step (c := 421) (N := 53887) (by decide) hfar hwp
        (by norm_num [weightNo8191, b421Min, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rcases supplier_3391_eq_or_large hpPrime hd with rfl | hfar
      · exact (hn6781 hp).elim
      · exact far_step (c := 3391) (N := 27127) (by decide) hfar hwp
          (by norm_num [weightNo8191, b3391Far, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower hpPrime (hpPrime.eq_two_or_odd.resolve_left (hP p hp).2)
        hd (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightNo8191, b13567, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [weightNo8191, weight, h8191, h3391, h421, h211, h13567,
      h3, h5, h7, h13, h31, h127])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightNo8191 hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightNo8191 x ∧ weightNo8191 x ≤ ratio x := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightNo8191 p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightNo8191 p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightNo8191 x ≤ C := by
    apply mersenne_product_sharp weightNo8191
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [weightNo8191, weight, ratio, b7, b13, b127]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightNo8191 x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        norm_num [weightNo8191, weight, ratio, b211Min, b421Min, b3391Far, b13567]
  have hC0 : 0 ≤ C := by
    norm_num [C, mersenneExceptions, Finset.prod_insert, weightNo8191, weight, ratio, b7, b13, b127]
  have hD0 : 0 ≤ D := by
    norm_num [D, leafExceptions, Finset.prod_insert, weightNo8191, weight, ratio,
      b211Min, b421Min, b3391Far, b13567, leafTail]
  have hX : ∏ x ∈ L, weightNo8191 x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, Finset.prod_insert, weightNo8191, weight,
      ratio, b7, b13, b127, b211Min, b421Min, b3391Far, b13567, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- A large H2 solution with 3391 has 6781 or 8191 as a divisor. -/
theorem large_h2_3391_requires_6781_or_8191 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) : 6781 ∣ n ∨ 8191 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hpd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  exact (mem_6781_or_8191_of_mem_3391 hP hzP E h4 (by omega) (by omega) h127 h421 h3391).imp
    dvd_of_mem_prime_filter dvd_of_mem_prime_filter

set_option maxHeartbeats 2000000 in
/-- A simple supplier of 16381 in the large 8191 branch is at least 3472771. -/
theorem supplier_16381_ge_3472771 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hp : p ∈ P) (hd : 16381 ∣ p + 1) : 3472771 ≤ p := by
  by_contra! hbig
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 212 := by clear * - hk hbig; omega
  obtain ⟨i, j, a, b, hi1, hi9, hj1, ha1, hb1, rfl⟩ :=
    small_multiplier_shape hP hzP E hm4 hm he h127 h421 h3391 h8191 hp
      (by decide) (by decide) hk (by omega)
  have hpEq : p = 16381 * (2 ^ i * 53 ^ j * 13 ^ a * 127 ^ b) - 1 := by omega
  have hpPr := (hP p hp).1
  rw [hpEq] at hpPr
  clear * - hpPr hlim hi1 hi9 hj1 ha1 hb1
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  · exact not_prime_of_factor (d := 181) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 7) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 509) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 19) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hpPr
  · exact not_prime_of_factor (d := 233) (by decide) (by decide) (by decide) hpPr

private def b13Three : ℚ := 14 / 13
private def b7Three : ℚ := (8 / 7) * b13Three
private def b16381 : ℚ := (16382 / 16381) * ratio 3472771
private def b8191Three : ℚ := (8192 / 8191) * b16381
private def b3391Three : ℚ := (3392 / 3391) * ratio 1736191

private def weightThree (p : ℕ) : ℚ :=
  if p = 13 then b13Three else if p = 7 then b7Three else
    if p = 16381 then b16381 else if p = 8191 then b8191Three else
    if p = 3391 then b3391Three else if p = 421 then b421Min else
    if p = 211 then b211Min else weight p

private theorem weightThree_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h13567 : p ≠ 13567) :
    1 + 1 / (p : ℚ) ≤ weightThree p ∧ weightThree p ≤ ratio p := by
  by_cases h13 : p = 13
  · subst p; norm_num [weightThree, ratio, b13Three]
  by_cases h7 : p = 7
  · subst p; norm_num [weightThree, ratio, b7Three, b13Three]
  by_cases h16381 : p = 16381
  · subst p; norm_num [weightThree, ratio, b16381]
  by_cases h8191 : p = 8191
  · subst p; norm_num [weightThree, ratio, b8191Three, b16381]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightThree, ratio, b3391Three]
  by_cases h421 : p = 421
  · subst p; norm_num [weightThree, ratio, b421Min]
  by_cases h211 : p = 211
  · subst p; norm_num [weightThree, ratio, b211Min, b421Min]
  simpa only [weightThree, if_neg h13, if_neg h7, if_neg h16381, if_neg h8191, if_neg h3391,
    if_neg h421, if_neg h211] using weight_bounds hp h31 h13567

set_option maxHeartbeats 3500000 in
/-- If 3 divides the odd half of the 2-exponent, the large 8191 branch without 13567 requires 27127. -/
theorem mem_27127_of_mem_8191_of_three_dvd_half {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P)
    (h8191P : 8191 ∈ P) (hn13567 : 13567 ∉ P) (hmThree : 3 ∣ m / 2) : 27127 ∈ P := by
  classical
  by_contra hn27127
  have hdiv := mem_13567_or_16381_or_27127_of_mem_8191 hP hzP E hm4 hm he
    h127P h421P h3391P h8191P
  have h16381P := Or.resolve_right (hdiv.resolve_left hn13567) hn27127
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightThree p ∧ weightThree p ≤ ratio p :=
    fun p hp => weightThree_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightThree c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightThree p ≤ weightThree c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hpPrime := (hP p hp).1
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightThree, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightThree, b7Three, b13Three]
    by_cases h13 : c = 13
    · subst c
      exact (BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E hm4 hp hd hmThree).elim
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [weightThree, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightThree, weight, b211Min, b421Min]
    by_cases h421 : c = 421
    · subst c
      have hfar : 53887 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
        · exact ((by decide : ¬ (421 : ℕ) ≤ 13)
            (hmin 13 (by norm_num) (by decide) (by decide) (by decide))).elim
        · exact hfar
      exact far_step (c := 421) (N := 53887) (by decide) hfar hwp
        (by norm_num [weightThree, b421Min, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rcases supplier_3391_eq_or_ge_1736191 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd with rfl | hfar
      · exact (hn27127 hp).elim
      · exact far_step (c := 3391) (N := 1736191) (by decide) hfar hwp
          (by norm_num [weightThree, b3391Three, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [weightThree, b8191Three, b16381]
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
        (by norm_num [weightThree, b16381, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weightThree, weight, h8191, h16381, h3391, h421, h211, h13567,
      h3, h5, h7, h13, h31, h127])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightThree hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightThree x ∧ weightThree x ≤ ratio x := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightThree p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightThree p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightThree x ≤ C := by
    apply mersenne_product_sharp weightThree
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [weightThree, weight, ratio, b7Three, b13Three, b127, b8191Three, b16381]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightThree x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        norm_num [weightThree, weight, ratio, b211Min, b421Min, b3391Three]
  have hC0 : 0 ≤ C := by
    norm_num [C, mersenneExceptions, Finset.prod_insert, weightThree, weight, ratio, b7Three, b13Three, b127, b8191Three, b16381]
  have hD0 : 0 ≤ D := by
    norm_num [D, leafExceptions, Finset.prod_insert, weightThree, weight, ratio,
      b211Min, b421Min, b3391Three, leafTail]
  have hX : ∏ x ∈ L, weightThree x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, Finset.prod_insert, weightThree, weight,
      ratio, b7Three, b13Three, b127, b8191Three, b16381, b211Min, b421Min, b3391Three, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

/-- If the odd half of the 2-exponent is divisible by 3, 27127 divides the 8191 branch without 13567. -/
theorem large_h2_8191_requires_27127_of_three_dvd_half {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n)
    (hn13567 : ¬ 13567 ∣ n) (hmThree : 3 ∣ padicValNat 2 n / 2) : 27127 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) :
      p ∈ P := mem_prime_filter_of_dvd h.2.ne' hp hp2 hp53 hpd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  exact dvd_of_mem_prime_filter (mem_27127_of_mem_8191_of_three_dvd_half
    hP hzP E h4 (by omega) (by omega) h127 h421 h3391 h8191
    (fun hp => hn13567 (dvd_of_mem_prime_filter hp)) hmThree)

private theorem source_13_below_176383_table {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 13)
    (hj : j ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1)
    (hlim : 2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b < 13568)
    (hplo : 43783 ≤ 13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1)
    (hp : (13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1).Prime) :
    13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 = 43783 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 199) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · rfl
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 23) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) hp).elim

set_option maxHeartbeats 3500000 in
/-- In the large 8191 branch without 27127, only 43783 can supply 13 below 176383. -/
theorem supplier_13_eq_or_ge_176383_of_mem_8191 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 3 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h8191 : 8191 ∈ P)
    (hn27127 : 27127 ∉ P) (hp : p ∈ P) (hd : 13 ∣ p + 1) :
    p = 43783 ∨ 176383 ≤ p := by
  by_cases hlarge : 176383 ≤ p
  · exact Or.inr hlarge
  left
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he h127 h421 h h3391
  have hplo : 43783 ≤ p :=
    (supplier_13_eq_or_large hP hzP E hm4 hm he h127 h421 hp hd).resolve_left
      (fun eq => hn3301 (eq ▸ hp))
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 13568 := by clear * - hk hlarge; omega
  have hodd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by
    have ho := Nat.odd_iff.mp hodd
    clear * - ho
    omega)
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  let T : Finset ℕ := {2, 53, 127, 421}
  have hsub : k.primeFactors ⊆ T := by
    intro r hr
    by_contra hnT
    obtain ⟨hrPr, hrk, _⟩ := Nat.mem_primeFactors.mp hr
    have hr2 : r ≠ 2 := fun heq => hnT (by simp [T, heq])
    have hr53 : r ≠ 53 := fun heq => hnT (by simp [T, heq])
    have hr127 : r ≠ 127 := fun heq => hnT (by simp [T, heq])
    have hr421 : r ≠ 421 := fun heq => hnT (by simp [T, heq])
    have hrd : r ∣ p + 1 := hk.symm ▸ hrk.mul_left 13
    have h2r := (hrPr.odd_of_ne_two hr2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hrk
    have hrSmall := Nat.le_of_dvd hkpos h2r
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr53) p hp hrd
    have hrCore : r ∈ core8191 := by
      by_contra hnCore
      have hcut := (cutoffs_8191 hP hzP E hm4 hm he h127 h421 h3391 h8191).1 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 211 ∨ r = 3391 := by
      simp only [core8191, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr127 hr421 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hplo
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hplo
      omega
    · exact F6 13 (by norm_num) (by decide) (by decide) p hp
        (hk.symm ▸ Nat.mul_dvd_mul_left 13 hrk)
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hplo
      omega
    · have hbound := (supplier_3391_eq_or_ge_1736191 hP hzP E hm4 hm he
        h127 h421 h3391 h8191 hp hrd).resolve_left (fun eq => hn27127 (eq ▸ hp))
      clear * - hbound hlarge
      omega
  have hfacOne (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization q by omega)
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
      (hk.symm ▸ (show q * q ∣ k from by simpa only [pow_two] using hpow).mul_left 13)
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 13 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 14 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 13568 ≤ 2 ^ 14).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 3 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 13568 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkpos hpow))
  have ha := hfacOne 127 (by norm_num) (by decide) (by decide)
  have hb := hfacOne 421 (by norm_num) (by decide) (by decide)
  have hform : k = 2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421 := by
    calc
      k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hkpos)
      _ = ∏ q ∈ T, q ^ k.factorization q := by
        apply Finset.prod_subset hsub
        intro q _ hq
        have hq0 : k.factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa only [Nat.support_factorization] using hq
        simp [hq0]
      _ = _ := by norm_num [T, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  have hpEq : p = 13 * (2 ^ k.factorization 2 * 53 ^ k.factorization 53 *
      127 ^ k.factorization 127 * 421 ^ k.factorization 421) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPrime := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPrime hplo ⊢
  exact source_13_below_176383_table hi1 hi hj ha hb hlim hplo hpPrime

private def b13With16381 (near : Bool) : ℚ :=
  (14 / 13) * ratio (if near then 43783 else 176383)

private def b7With16381 (near : Bool) : ℚ := (8 / 7) * b13With16381 near

private def b421With16381 (near : Bool) : ℚ := if near then 422 / 421 else b421Min

private def b211With16381 (near : Bool) : ℚ := (212 / 211) * b421With16381 near

private def weightWith16381 (near : Bool) (p : ℕ) : ℚ :=
  if p = 13 then b13With16381 near else if p = 7 then b7With16381 near else
    if p = 421 then b421With16381 near else if p = 211 then b211With16381 near else weightThree p

private theorem weightWith16381_bounds (near : Bool) {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h13567 : p ≠ 13567) :
    1 + 1 / (p : ℚ) ≤ weightWith16381 near p ∧ weightWith16381 near p ≤ ratio p := by
  by_cases h13 : p = 13
  · subst p; cases near <;> norm_num [weightWith16381, ratio, b13With16381]
  by_cases h7 : p = 7
  · subst p; cases near <;> norm_num [weightWith16381, ratio, b7With16381, b13With16381]
  by_cases h421 : p = 421
  · subst p; cases near <;> norm_num [weightWith16381, ratio, b421With16381, b421Min]
  by_cases h211 : p = 211
  · subst p; cases near <;> norm_num [weightWith16381, ratio, b211With16381, b421With16381, b421Min]
  simpa only [weightWith16381, if_neg h13, if_neg h7, if_neg h421, if_neg h211]
    using weightThree_bounds hp h31 h13567

set_option maxHeartbeats 4000000 in
/-- The large branch with 3391, 8191 and 16381 but no 13567 also contains 27127. -/
theorem mem_27127_of_mem_16381 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h8191P : 8191 ∈ P)
    (h16381P : 16381 ∈ P) (hn13567 : 13567 ∉ P) : 27127 ∈ P := by
  classical
  by_contra hn27127
  let near := decide (43783 ∈ P)
  have hNear : near = true ↔ 43783 ∈ P := by simp [near]
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWith16381 near p ∧ weightWith16381 near p ≤ ratio p :=
    fun p hp => weightWith16381_bounds near (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn13567 (h ▸ hp))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWith16381 near c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * weightWith16381 near p ≤ weightWith16381 near c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWith16381, weightThree, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [weightWith16381, b7With16381]
    by_cases h13 : c = 13
    · subst c
      by_cases hnear : near = true
      · have hfar := (supplier_13_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd).resolve_left
          (fun eq => hn3301 (eq ▸ hp))
        exact far_step (c := 13) (N := 43783) (by decide) hfar hwp
          (by norm_num [weightWith16381, b13With16381, ratio, hnear])
      · rcases supplier_13_eq_or_ge_176383_of_mem_8191 hP hzP E hm4 hm he3
          h127P h421P h3391P h8191P hn27127 hp hd with rfl | hfar
        · exact (hnear (hNear.mpr hp)).elim
        · exact far_step (c := 13) (N := 176383) (by decide) hfar hwp
            (by norm_num [weightWith16381, b13With16381, ratio, hnear])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [weightWith16381, weightThree, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [weightWith16381, b211With16381]
    by_cases h421 : c = 421
    · subst c
      have hbad : p ≠ 43783 := by
        rintro rfl
        exact (by decide : ¬ (421 : ℕ) ≤ 13)
          (hmin 13 (by norm_num) (by decide) (by decide) (by decide))
      by_cases hnear : near = true
      · exact (hbad (F3 421 (by norm_num) (by decide) (by decide) p hp 43783
          (hNear.mp hnear) hd (by decide))).elim
      · have hfar := (supplier_421_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd).resolve_left hbad
        exact far_step (c := 421) (N := 53887) (by decide) hfar hwp
          (by norm_num [weightWith16381, b421With16381, b421Min, ratio, hnear])
    by_cases h3391 : c = 3391
    · subst c
      rcases supplier_3391_eq_or_ge_1736191 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd with rfl | hfar
      · exact (hn27127 hp).elim
      · exact far_step (c := 3391) (N := 1736191) (by decide) hfar hwp
          (by norm_num [weightWith16381, weightThree, b3391Three, ratio])
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (by norm_num) (by decide) (by decide) p hp 16381 h16381P hd (by decide)]
      norm_num [weightWith16381, weightThree, b8191Three, b16381]
    by_cases h16381 : c = 16381
    · subst c
      have hfar := supplier_16381_ge_3472771 hP hzP E hm4 hm he3 h127P h421P h3391P h8191P hp hd
      exact far_step (c := 16381) (N := 3472771) (by decide) hfar hwp
        (by norm_num [weightWith16381, weightThree, b16381, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h13567 : c ≠ 13567 := fun h => hn13567 (h ▸ hc)
    exact (hne (by simp [weightWith16381, weightThree, weight, h8191, h16381, h3391, h421, h211,
      h13567, h3, h5, h7, h13, h31, h127])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E (weightWith16381 near) hBd hstep
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWith16381 near x ∧ weightWith16381 near x ≤ ratio x := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  let C := (∏ p ∈ mersenneExceptions, weightWith16381 near p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, weightWith16381 near p) * leafTail
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWith16381 near x ≤ C := by
    apply mersenne_product_sharp (weightWith16381 near)
    · intro x hx; exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        cases near <;> norm_num [weightWith16381, weightThree, weight, ratio,
          b7With16381, b13With16381, b127, b8191Three, b16381]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWith16381 near x ≤ D := by
    apply leaf_cap_for_weight
    · intro x hx; exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxd⟩ := Finset.mem_filter.mp hx
      exact ⟨hxd, hf x hxL⟩
    · intro x hx; exact hβ x (Finset.mem_filter.mp hx).1
    · intro x hx
      simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        cases near <;> norm_num [weightWith16381, weightThree, weight, ratio,
          b211With16381, b421With16381, b421Min, b3391Three]
  have hC0 : 0 ≤ C := by
    by_cases hn : near = true <;> norm_num [hn, C, mersenneExceptions, Finset.prod_insert, weightWith16381, weightThree,
      weight, ratio, b7With16381, b13With16381, b127, b8191Three, b16381]
  have hD0 : 0 ≤ D := by
    by_cases hn : near = true <;> norm_num [hn, D, leafExceptions, Finset.prod_insert, weightWith16381, weightThree,
      weight, ratio, b211With16381, b421With16381, b421Min, b3391Three, leafTail]
  have hX : ∏ x ∈ L, weightWith16381 near x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    by_cases hn : near = true <;> norm_num [hn, C, D, mersenneExceptions, leafExceptions, Finset.prod_insert, weightWith16381,
      weightThree, weight, ratio, b7With16381, b13With16381, b127, b8191Three, b16381,
      b211With16381, b421With16381, b421Min, b3391Three, leafTail]
  apply table_close hm ?_ (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl D) hnum
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

end OMA.Erdos1052Z53With421.Branch8191
