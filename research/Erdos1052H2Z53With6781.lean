import Erdos1052H2Z53FurtherDivisors
import Erdos1052H2Z23BothExtensions

/-!
# The Erdős 1052 H2 branch containing 3391 and 6781

With repeated prime 53, the product balance and a sharpened estimate of
the tails force 13567 whenever both 3391 and 6781 occur.
-/

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions mersenne_product_sharp)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound fiber_bound B_nonneg kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def b13 : ℚ := (14 / 13) * (43784 / 43782)
private def b7 : ℚ := (8 / 7) * b13
private def b127 : ℚ := (128 / 127) * (430784 / 430782)
private def b421 : ℚ := (422 / 421) * (53888 / 53886)
private def b211 : ℚ := (212 / 211) * b421
private def b6781 : ℚ := (6782 / 6781) * (216992 / 216990)
private def b3391 : ℚ := (3392 / 3391) * b6781

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5 else if p = 5 then 6 / 5 else if p = 7 then b7 else
    if p = 13 then b13 else if p = 31 then 1 else if p = 127 then b127 else
    if p = 421 then b421 else if p = 211 then b211 else if p = 3391 then b3391 else
    if p = 6781 then b6781 else if p = 8191 then 1 else ratio p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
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
  · subst p; norm_num [weight, ratio, b3391, b6781]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weight, ratio, b6781]

  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h31,
    if_neg h127, if_neg h421, if_neg h211, if_neg h3391, if_neg h6781, if_neg h8191]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem not_prime_of_factor {p d : ℕ} (hd : d ∣ p) (h1 : 1 < d)
    (hlt : d < p) (hp : p.Prime) : False := by
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private def leafExceptions : Finset ℕ := {211, 3391, 13567, 1438207}
private def leafBase : Finset ℕ := {211, 3391, 1438207}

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

private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, weight p) * (536870912 / 536870911)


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


private def leafCap : ℚ := (b211 * b3391 * ratio 1438207) * leafTail

private theorem leaf_cap {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (h13567 : 13567 ∉ T) (hβ : ∀ p ∈ T, 1 ≤ weight p ∧ weight p ≤ ratio p) :
    ∏ p ∈ T, weight p ≤ leafCap := by
  have hD : ∀ p ∈ leafBase, 1 ≤ weight p := by
    intro p hp
    simp only [leafBase, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [weight, b211, b421, b3391, b6781, ratio]
  have hEq : ∏ p ∈ leafBase, weight p = b211 * b3391 * ratio 1438207 := by
    rw [leafBase, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, b211, b421, b3391, b6781, ratio]
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ leafBase)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := leaf_tail_bound (fun p hp => (hTp p (hr p hp)).1) (fun p hp => by
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl)
    · exact (Finset.mem_filter.mp hp).2 (by decide)
    · exact (Finset.mem_filter.mp hp).2 (by decide)
    · exact h13567 (hr 13567 hp)
    · exact (Finset.mem_filter.mp hp).2 (by decide)) (fun p hp => by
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
  have h := split_product weight hβ hD
  rw [hEq] at h
  exact h.trans (mul_le_mul_of_nonneg_left htail (by norm_num [b211, b421, b3391, b6781, ratio]))

private theorem mersenne_exception_weights : ∀ p ∈ mersenneExceptions, 1 ≤ weight p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight, b7, b13, b127, ratio]

/-- In the 6781 branch, the simple primes must also include 13567. -/
theorem mem_13567_of_mem_6781 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P) :
    13567 ∈ P := by
  classical
  by_contra hn13567
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ratio p :=
    fun p hp => weight_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
    intro p hp c hc hd hmin hne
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
      rcases supplier_13_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 13) (N := 43783) (by decide) hfar hwp (by norm_num [weight, b13])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight, b211, b421]
    by_cases h421 : c = 421
    · subst c
      have hfar : 53887 ≤ p := by
        rcases supplier_421_eq_or_large hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
        · exact False.elim ((by decide : ¬ 421 ≤ 13)
            (hmin 13 (by decide) (by decide) (by decide) (by decide)))
        · exact hfar
      exact far_step (c := 421) (N := 53887) (by decide) hfar hwp (by norm_num [weight, b421])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [weight, b6781])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weight, ratio, h3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191])).elim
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

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight x ≤ mersenneCap := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight x ≤ leafCap := by
    apply leaf_cap
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun hx => hn13567 (hLP (Finset.mem_filter.mp hx).1)
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hC0 : 0 ≤ mersenneCap := by
    norm_num [mersenneCap, mersenneExceptions, Finset.prod_insert, weight, ratio, b7, b13, b127]
  have hD0 : 0 ≤ leafCap := by
    norm_num [leafCap, leafTail, ratio, b211, b421, b3391, b6781]
  have hX : ∏ x ∈ L, weight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
    norm_num [mersenneCap, mersenneExceptions, leafCap, leafTail, Finset.prod_insert,
      weight, ratio, b7, b13, b127, b211, b421, b3391, b6781]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum

def core6781 : Finset ℕ := {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567}

/-- The forced primes leave room only for additional simple primes
of size at least 22539. -/
theorem additional_simple_prime_bound {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P) :
    ∀ p ∈ P, p ∉ core6781 → 22539 ≤ p := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781
  have hS : core6781 ⊆ P := by
    intro p hp
    simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcut : (2 : ℚ) ≤ (1 + 1 / (22538 : ℚ)) * ∏ p ∈ core6781, (1 + 1 / (p : ℚ)) := by
    norm_num [core6781, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP hz E hS hcut p hp hn)

/-- If 3391 and 6781 divide a large H2 solution with repeated prime 53,
then 13567 divides it and 16381 does not. -/
theorem large_h2_divisors_of_6781 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n) :
    13567 ∣ n ∧ ¬ 16381 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  refine ⟨dvd_of_mem _ (mem_13567_of_mem_6781 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781), ?_⟩
  intro hd16381
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  exact (by decide : ¬ 22539 ≤ 16381)
    (additional_simple_prime_bound hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 16381 h16381 (by decide))

/-- If 53887 is absent, a source with 421 as its least simple prime
divisor has to be at least 862207. -/
theorem supplier_421_kept_large {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hn53887 : 53887 ∉ P) (hp : p ∈ P) (hd : 421 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → 421 ≤ q) :
    862207 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by omega
  have hlim : k < 2048 := by omega
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hOddFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hc53 : c ∉ ({53} : Finset ℕ) := Finset.notMem_singleton.mpr hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left 421
    have hcP := F1 c hc hc2 hc53 p hp hcd
    have hclo := hmin c hc hc2 hc53 hcd
    have hchi := Nat.le_of_dvd hkpos hck
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcFar := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      omega
    have hcEq : c = 421 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      omega
    rw [hcEq] at hck
    exact F6 421 (by norm_num) (by decide) (by decide) p hp
      (hk.symm ▸ Nat.mul_dvd_mul_left 421 hck)
  obtain ⟨i, j, hkform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hOddFactors
  have hi : i ≤ 10 := by
    by_contra! hi
    have hh : 2048 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    exact (by omega : ¬ 2048 ≤ k)
      (hkform ▸ hh.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hj : j ≤ 1 := by
    by_contra! hj
    have hh : 53 ^ 2 ≤ 53 ^ j := Nat.pow_le_pow_right (by decide : 0 < 53) hj
    exact (by omega : ¬ 53 ^ 2 ≤ k)
      (hkform ▸ hh.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have hpEq : p = 421 * (2 ^ i * 53 ^ j) - 1 := by rw [← hkform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  have hp53887 : p ≠ 53887 := fun h => hn53887 (h ▸ hp)
  rw [hpEq] at hpPr hp53887
  rw [hkform] at hlim
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr
  all_goals norm_num at hp53887


private def b13Third : ℚ := 14 / 13
private def b7Third : ℚ := (8 / 7) * b13Third
private def b421Third : ℚ := (422 / 421) * (862208 / 862206)
private def b211Third : ℚ := (212 / 211) * b421Third
private def b13567 : ℚ := (13568 / 13567) * (46019264 / 46019262)

private def weightThird (p : ℕ) : ℚ :=
  if p = 7 then b7Third else if p = 13 then b13Third else
    if p = 421 then b421Third else if p = 211 then b211Third else
    if p = 13567 then b13567 else weight p

private theorem weight_third_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightThird p ∧ weightThird p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; norm_num [weightThird, ratio, b7Third, b13Third]
  by_cases h13 : p = 13
  · subst p; norm_num [weightThird, ratio, b13Third]
  by_cases h421 : p = 421
  · subst p; norm_num [weightThird, ratio, b421Third]
  by_cases h211 : p = 211
  · subst p; norm_num [weightThird, ratio, b211Third, b421Third]
  by_cases h13567 : p = 13567
  · subst p; norm_num [weightThird, ratio, b13567]
  simpa only [weightThird, if_neg h7, if_neg h13, if_neg h421, if_neg h211, if_neg h13567]
    using weight_bounds hp h31 h8191

private def leafCapThird : ℚ := (∏ p ∈ leafExceptions, weightThird p) * leafTail
private def mersenneCapThird : ℚ :=
  (∏ p ∈ mersenneExceptions, weightThird p) * (536870912 / 536870911)

private theorem leaf_cap_third {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ weightThird p ∧ weightThird p ≤ ratio p) :
    ∏ p ∈ T, weightThird p ≤ leafCapThird := by
  have hD : ∀ p ∈ leafExceptions, 1 ≤ weightThird p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [weightThird, weight, b211Third, b421Third, b3391, b6781, ratio, b13567]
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

  exact (split_product weightThird hβ hD).trans
    (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))

private theorem mersenne_exception_weights_third : ∀ p ∈ mersenneExceptions, 1 ≤ weightThird p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightThird, weight, b7Third, b13Third, b127, ratio]

/-- If 3 divides the half of the exponent of two, the branch containing
3391 and 6781 requires the simple prime 53887. -/
theorem mem_53887_of_three_dvd_half {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) :
    53887 ∈ P := by
  classical
  by_contra hn53887
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightThird p ∧
      weightThird p ≤ ratio p :=
    fun p hp => weight_third_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightThird c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightThird p ≤ weightThird c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightThird, b7Third, b13Third]
    by_cases h13 : c = 13
    · subst c
      exact (BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3).elim
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weightThird, weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightThird, b211Third, b421Third]
    by_cases h421 : c = 421
    · subst c
      have hfar := supplier_421_kept_large hP hzP E hm4 hm he h127P h421P h3391P h6781P hn53887 hp hd hmin
      exact far_step (c := 421) (N := 862207) (by decide) hfar hwp
        (by norm_num [weightThird, b421Third])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [weightThird, weight, b6781])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightThird hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightThird x ∧
      weightThird x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightThird x ≤ mersenneCapThird := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_third
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightThird x ≤ leafCapThird := by
    apply leaf_cap_third
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hC0 : 0 ≤ mersenneCapThird := by
    norm_num [mersenneCapThird, mersenneExceptions, Finset.prod_insert, weightThird, weight, ratio, b7Third, b13Third, b127]
  have hD0 : 0 ≤ leafCapThird := by
    norm_num [leafCapThird, leafExceptions, Finset.prod_insert, leafTail, weightThird, weight, ratio, b211Third, b421Third, b3391, b6781, b13567]
  have hX : ∏ x ∈ L, weightThird x ≤ mersenneCapThird * leafCapThird := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCapThird * leafCapThird) < 2 := by
    norm_num [mersenneCapThird, mersenneExceptions, leafCapThird, leafExceptions, leafTail,
      Finset.prod_insert, weightThird, weight, ratio, b7Third, b13Third, b127, b211Third, b421Third,
      b3391, b6781, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum

/-- A large H2 solution with repeated prime 53, divisors 3391 and 6781,
and 3 dividing its half exponent of two also has divisor 53887. -/
theorem large_h2_divisor_53887_of_three_dvd_half {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd3 : 3 ∣ padicValNat 2 n / 2) :
    53887 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  exact dvd_of_mem _ (mem_53887_of_three_dvd_half hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 hd3)

/-- The small possible multipliers of a supplier for 53887 or 107773
can only have 2 and 53 as prime factors in the branch with 3 dividing the half exponent. -/
private theorem small_supplier_multiplier {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hq : 5 < q) (hp : p ∈ P) (hk : p + 1 = q * k) (hlim : k < 64) :
    ∃ i j, i ≤ 5 ∧ j ≤ 1 ∧ k = 2 ^ i * 53 ^ j := by
  have hkpos : 0 < k := by
    by_contra! hk0
    have heq : k = 0 := by omega
    simp [heq] at hk
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hc53 : c ∉ ({53} : Finset ℕ) := Finset.notMem_singleton.mpr hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left q
    have hcP := F1 c hc hc2 hc53 p hp hcd
    have hchi := Nat.le_of_dvd hkpos hck
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcFar := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      omega
    rcases hcEq with rfl | rfl | rfl | rfl
    · have hp5 := h3src p hp hcd
      subst p
      rcases hck with ⟨t, rfl⟩
      by_cases ht : t = 0
      · simp [ht] at hk
      · have ht : 1 ≤ t := by omega
        have ht' : q * 3 ≤ q * (3 * t) := Nat.mul_le_mul_left q (by omega)
        omega
    · exact h5no p hp hcd
    · have hp13 := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hcd (by decide)
      subst p
      rcases hck with ⟨t, rfl⟩
      by_cases ht : t = 0
      · simp [ht] at hk
      · have ht : 1 ≤ t := by omega
        have hh : 7 * q ≤ q * (7 * t) := by
          calc
            7 * q = q * 7 := by ring
            _ ≤ q * (7 * t) := Nat.mul_le_mul_left q (by omega)
        omega
    · exact BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E hm4 hp hcd h3
  obtain ⟨i, j, hkform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 5 := by
    by_contra! hi
    have hh : 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    exact (by omega : ¬ 64 ≤ k)
      (hkform ▸ hh.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hj : j ≤ 1 := by
    by_contra! hj
    have hh : 53 ^ 2 ≤ 53 ^ j := Nat.pow_le_pow_right (by decide : 0 < 53) hj
    exact (by omega : ¬ 53 ^ 2 ≤ k)
      (hkform ▸ hh.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  exact ⟨i, j, hi, hj, hkform⟩

/-- Cutoffs for the next two suppliers when 3 divides the half exponent. -/
theorem supplier_53887_and_107773_cutoffs {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hp : p ∈ P) :
    (53887 ∣ p + 1 → p = 107773 ∨ 3448767 ≤ p) ∧
    (107773 ∣ p + 1 → 6897471 ≤ p) := by
  constructor
  · intro hd
    by_cases hlarge : 3448767 ≤ p
    · exact Or.inr hlarge
    left
    obtain ⟨k, hk⟩ := hd
    have hlim : k < 64 := by omega
    obtain ⟨i, j, hi, hj, hform⟩ :=
      small_supplier_multiplier hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 (by decide) hp hk hlim
    have hpEq : p = 53887 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
    have hpPr := (hP p hp).1
    rw [hpEq] at hpPr ⊢
    rw [hform] at hlim
    interval_cases i <;> interval_cases j
    all_goals norm_num at hlim
    all_goals norm_num at hpPr
    all_goals decide
  · intro hd
    by_contra! hlarge
    obtain ⟨k, hk⟩ := hd
    have hlim : k < 64 := by omega
    obtain ⟨i, j, hi, hj, hform⟩ :=
      small_supplier_multiplier hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 (by decide) hp hk hlim
    have hpEq : p = 107773 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
    have hpPr := (hP p hp).1
    rw [hpEq] at hpPr
    rw [hform] at hlim
    interval_cases i <;> interval_cases j
    all_goals norm_num at hlim
    all_goals norm_num at hpPr


private def b107773 : ℚ := (107774 / 107773) * (6897472 / 6897470)
private def b53887 : ℚ := (53888 / 53887) * b107773
private def b421Small : ℚ := (422 / 421) * b53887
private def b211Small : ℚ := (212 / 211) * b421Small

private def weightSmall (p : ℕ) : ℚ :=
  if p = 107773 then b107773 else if p = 53887 then b53887 else
    if p = 421 then b421Small else if p = 211 then b211Small else
    if p = 131071 then 1 else if p = 524287 then 1 else weightThird p

private theorem weight_small_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191)
    (h131071 : p ≠ 131071) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ weightSmall p ∧ weightSmall p ≤ ratio p := by
  by_cases h107773 : p = 107773
  · subst p; norm_num [weightSmall, ratio, b107773]
  by_cases h53887 : p = 53887
  · subst p; norm_num [weightSmall, ratio, b53887, b107773]
  by_cases h421 : p = 421
  · subst p; norm_num [weightSmall, ratio, b421Small, b53887, b107773]
  by_cases h211 : p = 211
  · subst p; norm_num [weightSmall, ratio, b211Small, b421Small, b53887, b107773]
  simpa only [weightSmall, if_neg h107773, if_neg h53887, if_neg h421, if_neg h211, if_neg h131071, if_neg h524287]
    using weight_third_bounds hp h31 h8191

private def leafCapSmall : ℚ := (∏ p ∈ leafExceptions, weightSmall p) * leafTail
private def mersenneCapSmall : ℚ :=
  (∏ p ∈ mersenneExceptions, weightSmall p) * (536870912 / 536870911)

private theorem leaf_cap_small {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ weightSmall p ∧ weightSmall p ≤ ratio p) :
    ∏ p ∈ T, weightSmall p ≤ leafCapSmall := by
  have hD : ∀ p ∈ leafExceptions, 1 ≤ weightSmall p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [weightSmall, weightThird, weight, b211Small, b421Small, b53887, b107773, b3391, b6781, ratio, b13567]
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

  exact (split_product weightSmall hβ hD).trans
    (mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p hp)))

private theorem mersenne_exception_weights_small : ∀ p ∈ mersenneExceptions, 1 ≤ weightSmall p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightSmall, weightThird, weight, b7Third, b13Third, b127, ratio]

/-- The branch with 3391, 6781 and 3 dividing the half exponent
requires one of 131071 and 524287. -/
theorem mem_mersenne_of_three_dvd_half {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) :
    131071 ∈ P ∨ 524287 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn131071, hn524287⟩ := hn
  have h53887P := mem_53887_of_three_dvd_half hP hzP E hm4 hm he h127P h421P h3391P h6781P h3
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightSmall p ∧
      weightSmall p ≤ ratio p :=
    fun p hp => weight_small_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
      (fun heq => hn131071 (heq ▸ hp)) (fun heq => hn524287 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightSmall c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightSmall p ≤ weightSmall c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightSmall, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightSmall, weightThird, b7Third, b13Third]
    by_cases h13 : c = 13
    · subst c
      exact (BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3).elim
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weightSmall, weightThird, weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightSmall, weightThird, weight, b211Small, b421Small, b53887, b107773, b3391, b6781, ratio, b13567]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [weightSmall, b421Small, b53887, b107773]
    by_cases h53887 : c = 53887
    · subst c
      rcases (supplier_53887_and_107773_cutoffs hP hzP E hm4 hm he h127P h421P h3391P h6781P h3 hp).1 hd with rfl | hfar
      · norm_num [weightSmall, b53887, b107773]
      · exact far_step (c := 53887) (N := 3448767) (by decide) hfar hwp
          (by norm_num [weightSmall, b53887, b107773])
    by_cases h107773 : c = 107773
    · subst c
      exact far_step (c := 107773) (N := 6897471) (by decide)
        ((supplier_53887_and_107773_cutoffs hP hzP E hm4 hm he h127P h421P h3391P h6781P h3 hp).2 hd)
        hwp (by norm_num [weightSmall, b107773])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightSmall, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightSmall, weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [weightSmall, weightThird, weight, b6781])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    have h131071 : c ≠ 131071 := fun heq => hn131071 (heq ▸ hc)
    have h524287 : c ≠ 524287 := fun heq => hn524287 (heq ▸ hc)
    exact (hne (by simp [weightSmall, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h107773, h131071, h524287])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightSmall hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightSmall x ∧
      weightSmall x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightSmall x ≤ mersenneCapSmall := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_small
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightSmall x ≤ leafCapSmall := by
    apply leaf_cap_small
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
  have hC0 : 0 ≤ mersenneCapSmall := by
    norm_num [mersenneCapSmall, mersenneExceptions, Finset.prod_insert, weightSmall, weightThird, weight, ratio, b7Third, b13Third, b127]
  have hD0 : 0 ≤ leafCapSmall := by
    norm_num [leafCapSmall, leafExceptions, Finset.prod_insert, leafTail, weightSmall, weightThird, weight, b211Small, b421Small, b53887, b107773, b3391, b6781, ratio, b13567]
  have hX : ∏ x ∈ L, weightSmall x ≤ mersenneCapSmall * leafCapSmall := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCapSmall * leafCapSmall) < 2 := by
    norm_num [mersenneCapSmall, mersenneExceptions, leafCapSmall, leafExceptions, leafTail,
      Finset.prod_insert, weightSmall, weightThird, weight, b211Small, b421Small, b53887, b107773, b3391, b6781, ratio, b13567, b7Third, b13Third, b127]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum

/-- A large H2 solution with repeated prime 53, divisors 3391 and 6781,
and 3 dividing its half exponent of two has divisor 131071 or 524287. -/
theorem large_h2_mersenne_of_three_dvd_half {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd3 : 3 ∣ padicValNat 2 n / 2) :
    131071 ∣ n ∨ 524287 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  exact Or.imp (dvd_of_mem 131071) (dvd_of_mem 524287)
    (mem_mersenne_of_three_dvd_half hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 hd3)


private theorem source_13_small_table {i j a b : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ 14) (hj : j ≤ 2)
    (ha : a ≤ 1) (hb : b ≤ 1) (hlim : 2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b < 23077)
    (hplo : 43783 ≤ 13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1)
    (hp : (13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1).Prime) :
    13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 = 43783 ∨
      13 * (2 ^ i * 53 ^ j * 127 ^ a * 421 ^ b) - 1 = 176383 := by
  interval_cases i <;> interval_cases j <;> interval_cases a <;> interval_cases b
  all_goals norm_num at hlim
  all_goals norm_num at hplo
  all_goals norm_num at hp
  all_goals decide


set_option maxHeartbeats 1500000 in
/-- In the 6781 branch, a simple source of 13 is 43783, 176383, or at least 300000. -/
theorem supplier_13_of_mem_6781 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (hp : p ∈ P) (hd : 13 ∣ p + 1) : p = 43783 ∨ p = 176383 ∨ 300000 ≤ p := by
  by_cases hlarge : 300000 ≤ p
  · exact Or.inr (Or.inr hlarge)
  have he3 : 3 ≤ e := by omega
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127 h421 h h3391
  have hplo : 43783 ≤ p :=
    (supplier_13_eq_or_large hP hzP E hm4 hm he3 h127 h421 hp hd).resolve_left
      (fun eq => hn3301 (eq ▸ hp))
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by clear * - hk; omega
  have hlim : k < 23077 := by clear * - hk hlarge; omega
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
    have hrCore : r ∈ core6781 := by
      by_contra hnCore
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 r hrP hnCore
      clear * - hcut hlim hrSmall
      omega
    have hrCase : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 13 ∨ r = 211 ∨ r = 3391 ∨ r = 6781 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hrCore
      clear * - hrCore hr127 hr421 hrSmall hlim
      omega
    rcases hrCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := h3src p hp hrd
      clear * - heq hplo
      omega
    · exact h5no p hp hrd
    · have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hrd (by decide)
      clear * - heq hplo
      omega
    · exact F6 13 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ Nat.mul_dvd_mul_left 13 hrk)
    · have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hrd (by decide)
      clear * - heq hplo
      omega
    · have heq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hrd (by decide)
      have hbad : ¬ 13 ∣ 6781 + 1 := by decide
      exact hbad (heq ▸ (show 13 ∣ p + 1 from ⟨k, hk⟩))
    · obtain ⟨l, hl⟩ := h2r
      have hl1 : l = 1 := by
        have hmul : (2 * 6781) * l < (2 * 6781) * 2 := by
          rw [← hl]
          exact hlim.trans_le (by decide)
        have hlt := Nat.lt_of_mul_lt_mul_left hmul
        have hl0 : l ≠ 0 := by
          intro hzero
          simp [hzero] at hl
          exact (Nat.ne_of_gt hkpos) hl
        clear * - hl0 hlt
        omega
      have hkEq : k = 13562 := by simpa [hl1] using hl
      have hpEq : p = 176305 := by clear * - hk hkEq; omega
      exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 176305) (by decide) (by decide))
        (hpEq ▸ (hP p hp).1)
  have hfacOne (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq53 : q ≠ 53) :
      k.factorization q ≤ 1 := by
    by_contra! hbad
    have hpow := (hq.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 2 ≤ k.factorization q by omega)
    exact F6 q hq hq2 (Finset.notMem_singleton.mpr hq53) p hp
      (hk.symm ▸ (show q * q ∣ k from by simpa only [pow_two] using hpow).mul_left 13)
  have hi1 : 1 ≤ k.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hkpos)).mp hkEven
  have hi : k.factorization 2 ≤ 14 := by
    by_contra! hbad
    have hpow := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 15 ≤ k.factorization 2 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 23077 ≤ 2 ^ 15).trans (Nat.le_of_dvd hkpos hpow))
  have hj : k.factorization 53 ≤ 2 := by
    by_contra! hbad
    have hpow := (hz.pow_dvd_iff_le_factorization (Nat.ne_of_gt hkpos)).mpr
      (show 3 ≤ k.factorization 53 by omega)
    exact (Nat.not_le.mpr hlim) ((by decide : 23077 ≤ 53 ^ 3).trans (Nat.le_of_dvd hkpos hpow))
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
  exact (source_13_small_table hi1 hi hj ha hb hlim hplo hpPrime).elim Or.inl (fun eq => Or.inr (Or.inl eq))

/-- Any odd prime source of 176383 is at least 3174893. -/
theorem supplier_176383_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 176383 ∣ p + 1) : 3174893 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have htwoK : 2 ∣ 176383 * k := by rw [← hk]; exact htwo
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp htwoK).resolve_left (by decide)
  have hkPos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hmul : 176383 * k < 176383 * 18 := by
    rw [← hk]
    exact Nat.succ_lt_succ hsmall
  have hkLt := Nat.lt_of_mul_lt_mul_left hmul
  have hkCases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 := by
    clear * - hkPos hkLt hkEven
    omega
  have hpForm : (176383 * k - 1).Prime := by simpa [← hk] using hp
  rcases hkCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 352765) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 705531) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 1058297) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1093 ∣ 1411063) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1763829) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2116595) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 2469361) (by decide) (by decide)) hpForm
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2822127) (by decide) (by decide)) hpForm

private def b13NoNear : ℚ := (14 / 13) * (300001 / 299999)
private def b7NoNear : ℚ := (8 / 7) * b13NoNear
private def b176383 : ℚ := (176384 / 176383) * (3174894 / 3174892)

private def weightNoNear (p : ℕ) : ℚ :=
  if p = 7 then b7NoNear else if p = 13 then b13NoNear else
    if p = 176383 then b176383 else weightThird p

private theorem weight_no_near_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightNoNear p ∧ weightNoNear p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; norm_num [weightNoNear, ratio, b7NoNear, b13NoNear]
  by_cases h13 : p = 13
  · subst p; norm_num [weightNoNear, ratio, b13NoNear]
  by_cases h176383 : p = 176383
  · subst p; norm_num [weightNoNear, ratio, b176383]
  simpa [weightNoNear, h7, h13, h176383] using weight_third_bounds hp h31 h8191

private def mersenneCapNoNear : ℚ :=
  (∏ p ∈ mersenneExceptions, weightNoNear p) * (536870912 / 536870911)

private theorem mersenne_exception_weights_no_near : ∀ p ∈ mersenneExceptions, 1 ≤ weightNoNear p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightNoNear, weightThird, weight, b7NoNear, b13NoNear, b127, ratio]


/-- When 3391 and 6781 occur, at least one of 43783 and 53887 occurs. -/
theorem mem_43783_or_53887_of_mem_6781 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    : 43783 ∈ P ∨ 53887 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn43783, hn53887⟩ := hn
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightNoNear p ∧
      weightNoNear p ≤ ratio p :=
    fun p hp => weight_no_near_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightNoNear c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightNoNear p ≤ weightNoNear c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightNoNear, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightNoNear, b7NoNear, b13NoNear]
    by_cases h13 : c = 13
    · subst c
      rcases supplier_13_of_mem_6781 hP hzP E hm4 hm he h127P h421P h3391P h6781P hp hd with hEq | hEq | hfar
      · exact (hn43783 (hEq ▸ hp)).elim
      · subst p
        norm_num [weightNoNear, b13NoNear, b176383]
      · exact far_step (c := 13) (N := 300000) (by decide) hfar hwp (by norm_num [weightNoNear, b13NoNear])
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 3174893) (by decide)
        (supplier_176383_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [weightNoNear, b176383])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weightNoNear, weightThird, weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightNoNear, weightThird, b211Third, b421Third]
    by_cases h421 : c = 421
    · subst c
      have hfar := supplier_421_kept_large hP hzP E hm4 hm he h127P h421P h3391P h6781P hn53887 hp hd hmin
      exact far_step (c := 421) (N := 862207) (by decide) hfar hwp
        (by norm_num [weightNoNear, weightThird, b421Third])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightNoNear, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightNoNear, weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [weightNoNear, weightThird, weight, b6781])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightNoNear, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h176383])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightNoNear hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightNoNear x ∧
      weightNoNear x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightNoNear x ≤ mersenneCapNoNear := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_no_near
  have hWeq : ∀ x ∈ L.filter (fun x => 53 ∣ x + 1), weightNoNear x = weightThird x := by
    intro x hx
    obtain ⟨hxL, hx53⟩ := Finset.mem_filter.mp hx
    have hn7 : x ≠ 7 := fun heq => (by decide : ¬ 53 ∣ 7 + 1) (heq ▸ hx53)
    have hn13 : x ≠ 13 := fun heq => (by decide : ¬ 53 ∣ 13 + 1) (heq ▸ hx53)
    have hn176383 : x ≠ 176383 := by
      intro heq
      exact (by decide : ¬ (13 : ℕ) = 53)
        (hf x hxL 13 (by norm_num) (by decide) (heq ▸ (by decide : 13 ∣ 176383 + 1)))
    simp [weightNoNear, hn7, hn13, hn176383]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightNoNear x ≤ leafCapThird := by
    rw [Finset.prod_congr rfl hWeq]
    apply leaf_cap_third
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · intro x hx
      rw [← hWeq x hx]
      exact hβ x (Finset.mem_filter.mp hx).1
  have hC0 : 0 ≤ mersenneCapNoNear := by
    norm_num [mersenneCapNoNear, mersenneExceptions, Finset.prod_insert, weightNoNear, weightThird, weight, ratio, b7NoNear, b13NoNear, b127]
  have hD0 : 0 ≤ leafCapThird := by
    norm_num [leafCapThird, leafExceptions, Finset.prod_insert, leafTail, weightThird, weight, ratio, b211Third, b421Third, b3391, b6781, b13567]
  have hX : ∏ x ∈ L, weightNoNear x ≤ mersenneCapNoNear * leafCapThird := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCapNoNear * leafCapThird) < 2 := by
    norm_num [mersenneCapNoNear, mersenneExceptions, leafCapThird, leafExceptions, leafTail,
      Finset.prod_insert, weightNoNear, weightThird, weight, ratio, b7NoNear, b13NoNear, b127, b211Third, b421Third,
      b3391, b6781, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum


/-- A large H2 solution with 3391 and 6781 has divisor 43783 or 53887. -/
theorem large_h2_divisor_43783_or_53887 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n) :
    (43783 ∣ n ∧ ¬ 53887 ∣ n ∧ ¬ 3 ∣ padicValNat 2 n / 2) ∨
    (53887 ∣ n ∧ ¬ 43783 ∣ n) := by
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
  have he4 : 4 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ n.factorization 53 → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hA (hd : 43783 ∣ n) : 43783 ∈ P := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd
  have hB (hd : 53887 ∣ n) : 53887 ∈ P := mem_of_dvd 53887 (by norm_num) (by decide) (by decide) hd
  have hnotBoth (hA : 43783 ∈ P) (hB : 53887 ∈ P) : False :=
    (by decide : ¬ (43783 : ℕ) = 53887)
      (F3 421 (by norm_num) (by decide) (by decide) 43783 hA 53887 hB (by decide) (by decide))
  rcases mem_43783_or_53887_of_mem_6781 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 with hA' | hB'
  · exact Or.inl ⟨dvd_of_mem _ hA', fun hd => hnotBoth hA' (hB hd),
      BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E h4 hA' (by decide)⟩
  · exact Or.inr ⟨dvd_of_mem _ hB', fun hd => hnotBoth (hA hd) hB'⟩


/-- With 43783 present, all its simple suppliers have size at least 5604223. -/
theorem supplier_43783_lower {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 43783 ∣ p + 1) : 5604223 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hlim : k < 128 := by
    have hmul : 43783 * k < 43783 * 128 := by
      rw [← hk]
      exact Nat.succ_lt_succ hsmall
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have htwoK : 2 ∣ 43783 * k := by rw [← hk]; exact htwo
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp htwoK).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left 43783
    have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp hcd
    have h2c := (hc.odd_of_ne_two hc2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hck
    have hchi := Nat.le_of_dvd hkpos h2c
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      clear * - hcut hchi hlim
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      clear * - hcCore hchi hlim
      omega
    rcases hcEq with rfl | rfl | rfl | rfl
    · have hEq := h3src p hp hcd
      exact (by decide : ¬ 43783 ∣ 5 + 1) (hEq ▸ (show 43783 ∣ p + 1 from ⟨k, hk⟩))
    · exact h5no p hp hcd
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hcd (by decide)
      exact (by decide : ¬ 43783 ∣ 13 + 1) (hEq ▸ (show 43783 ∣ p + 1 from ⟨k, hk⟩))
    · have hEq := F3 13 (by decide) (by decide) (by decide) p hp 43783 h43783 hcd (by decide)
      have hdiv : 43783 ∣ p + 1 := ⟨k, hk⟩
      rw [hEq] at hdiv
      exact (by decide : ¬ 43783 ∣ 43783 + 1) hdiv
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 6 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hj : j ≤ 1 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 128 ≤ 53 ^ 2).trans (hform ▸ hbig))
  have hpEq : p = 43783 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPr
  clear * - hi hj hlim hpPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr

private def b43783 : ℚ := (43784 / 43783) * (5604224 / 5604222)
private def b13With43783 : ℚ := (14 / 13) * b43783
private def b7With43783 : ℚ := (8 / 7) * b13With43783

private def weight43783 (p : ℕ) : ℚ :=
  if p = 7 then b7With43783 else if p = 13 then b13With43783 else if p = 43783 then b43783 else
    if p = 131071 then 1 else if p = 524287 then 1 else weightThird p

private theorem weight_43783_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191)
    (h131071 : p ≠ 131071) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ weight43783 p ∧ weight43783 p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; norm_num [weight43783, ratio, b7With43783, b13With43783, b43783]
  by_cases h13 : p = 13
  · subst p; norm_num [weight43783, ratio, b13With43783, b43783]
  by_cases h43783 : p = 43783
  · subst p; norm_num [weight43783, ratio, b43783]
  simpa [weight43783, h7, h13, h43783, h131071, h524287] using weight_third_bounds hp h31 h8191

private def mersenneCap43783 : ℚ :=
  (∏ p ∈ mersenneExceptions, weight43783 p) * (536870912 / 536870911)

private theorem mersenne_exception_weights_43783 : ∀ p ∈ mersenneExceptions, 1 ≤ weight43783 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight43783, weightThird, weight, b7With43783, b13With43783, b43783, b127, ratio]


/-- The 43783 branch requires at least one of the next two Mersenne primes. -/
theorem mem_mersenne_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 131071 ∈ P ∨ 524287 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn131071, hn524287⟩ := hn
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hn53887 : 53887 ∉ P := fun hp => (by decide : ¬ (43783 : ℕ) = 53887)
    (F3 421 (by norm_num) (by decide) (by decide) 43783 h43783P 53887 hp (by decide) (by decide))
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight43783 p ∧
      weight43783 p ≤ ratio p :=
    fun p hp => weight_43783_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
      (fun heq => hn131071 (heq ▸ hp)) (fun heq => hn524287 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight43783 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight43783 p ≤ weight43783 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp (by norm_num [weight43783, weightThird, weight, b127])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight43783, weightThird, b211Third, b421Third]
    by_cases h421 : c = 421
    · subst c
      have hfar := supplier_421_kept_large hP hzP E hm4 hm he h127P h421P h3391P h6781P hn53887 hp hd hmin
      exact far_step (c := 421) (N := 862207) (by decide) hfar hwp
        (by norm_num [weight43783, weightThird, b421Third])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weight43783, weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [weight43783, weightThird, weight, b6781])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    have h131071 : c ≠ 131071 := fun heq => hn131071 (heq ▸ hc)
    have h524287 : c ≠ 524287 := fun heq => hn524287 (heq ▸ hc)
    exact (hne (by simp [weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight43783 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight43783 x ∧
      weight43783 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight43783 x ≤ mersenneCap43783 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_43783
  have hWeq : ∀ x ∈ L.filter (fun x => 53 ∣ x + 1), weight43783 x = weightThird x := by
    intro x hx
    obtain ⟨hxL, hx53⟩ := Finset.mem_filter.mp hx
    have hn7 : x ≠ 7 := fun heq => (by decide : ¬ 53 ∣ 7 + 1) (heq ▸ hx53)
    have hn13 : x ≠ 13 := fun heq => (by decide : ¬ 53 ∣ 13 + 1) (heq ▸ hx53)
    have hn43783 : x ≠ 43783 := fun heq => (by decide : ¬ 53 ∣ 43783 + 1) (heq ▸ hx53)
    have hn131071 : x ≠ 131071 := fun heq => (by decide : ¬ 53 ∣ 131071 + 1) (heq ▸ hx53)
    have hn524287 : x ≠ 524287 := fun heq => (by decide : ¬ 53 ∣ 524287 + 1) (heq ▸ hx53)
    simp [weight43783, hn7, hn13, hn43783, hn131071, hn524287]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight43783 x ≤ leafCapThird := by
    rw [Finset.prod_congr rfl hWeq]
    apply leaf_cap_third
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · intro x hx
      rw [← hWeq x hx]
      exact hβ x (Finset.mem_filter.mp hx).1
  have hC0 : 0 ≤ mersenneCap43783 := by
    norm_num [mersenneCap43783, mersenneExceptions, Finset.prod_insert, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127]
  have hD0 : 0 ≤ leafCapThird := by
    norm_num [leafCapThird, leafExceptions, Finset.prod_insert, leafTail, weightThird, weight, ratio, b211Third, b421Third, b3391, b6781, b13567]
  have hX : ∏ x ∈ L, weight43783 x ≤ mersenneCap43783 * leafCapThird := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCap43783 * leafCapThird) < 2 := by
    norm_num [mersenneCap43783, mersenneExceptions, leafCapThird, leafExceptions, leafTail,
      Finset.prod_insert, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127, b211Third, b421Third,
      b3391, b6781, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch has divisor 131071 or 524287. -/
theorem large_h2_mersenne_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 131071 ∣ n ∨ 524287 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact (mem_mersenne_of_mem_43783 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783).imp
    (dvd_of_mem 131071) (dvd_of_mem 524287)


/-- In the 43783 branch a simple supplier of 127 is 430783 or at least 1500000. -/
theorem supplier_127_sharp_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 430783 ∨ 1500000 ≤ p := by
  by_cases hlarge : 1500000 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hlim : k < 12000 := by clear * - hk hlarge; omega
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left 127
    have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp hcd
    have h2c := (hc.odd_of_ne_two hc2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hck
    have hchi := Nat.le_of_dvd hkpos h2c
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      clear * - hcut hchi hlim
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 127 ∨ c = 211 ∨ c = 421 ∨ c = 3391 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      clear * - hcCore hchi hlim
      omega
    have hd : 127 ∣ p + 1 := ⟨k, hk⟩
    rcases hcEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 127 ∣ 5 + 1) ((h3src p hp hcd) ▸ hd)
    · exact h5no p hp hcd
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 13 + 1) (hEq ▸ hd)
    · have hEq := F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 43783 + 1) (hEq ▸ hd)
    · exact F6 127 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ Nat.mul_dvd_mul_left 127 hck)
    · have hEq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 421 + 1) (hEq ▸ hd)
    · have hEq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 43783 + 1) (hEq ▸ hd)
    · have hEq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 6781 + 1) (hEq ▸ hd)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 13 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 12000 ≤ 2 ^ 14).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 12000 ≤ 53 ^ 3).trans (hform ▸ hbig))
  have hpEq : p = 127 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPr ⊢
  clear * - hi hj hlim hpPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr
  all_goals decide

/-- In the 43783 branch a simple supplier of 127 is 430783 or at least 1000000. -/
theorem supplier_127_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 430783 ∨ 1000000 ≤ p := by
  rcases supplier_127_sharp_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783 hp hd with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.le_trans (by decide) h)

/-- An odd prime supplying 430783 is at least 2584697. -/
theorem supplier_430783_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 430783 ∣ p + 1) : 2584697 ≤ p := by
  by_contra! hsmall
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hlim : k < 6 := by
    have hmul : 430783 * k < 430783 * 6 := by
      rw [← hk]
      exact Nat.succ_lt_succ hsmall
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hc : k = 2 ∨ k = 4 := by clear * - hkpos hlim hkEven; omega
  rcases hc with rfl | rfl
  · have hEq : p = 861565 := by norm_num at hk; omega
    exact not_prime_of_factor (d := 5) (by decide) (by decide) (by decide) (hEq ▸ hp)
  · have hEq : p = 1723131 := by norm_num at hk; omega
    exact not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) (hEq ▸ hp)

private def b430783 : ℚ := (430784 / 430783) * (2584698 / 2584696)
private def b127Sharp : ℚ := (128 / 127) * b430783

private def weight131071 (p : ℕ) : ℚ :=
  if p = 127 then b127Sharp else if p = 430783 then b430783 else
    if p = 524287 then ratio p else weight43783 p

private theorem weight_131071_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31)
    (h8191 : p ≠ 8191) (h131071 : p ≠ 131071) :
    1 + 1 / (p : ℚ) ≤ weight131071 p ∧ weight131071 p ≤ ratio p := by
  by_cases h127 : p = 127
  · subst p; norm_num [weight131071, ratio, b127Sharp, b430783]
  by_cases h430783 : p = 430783
  · subst p; norm_num [weight131071, ratio, b430783]
  by_cases h524287 : p = 524287
  · subst p; norm_num [weight131071, ratio]
  simpa only [weight131071, if_neg h127, if_neg h430783, if_neg h524287]
    using weight_43783_bounds hp h31 h8191 h131071 h524287

private def mersenneCap131071 : ℚ :=
  (∏ p ∈ mersenneExceptions, weight131071 p) * (536870912 / 536870911)

private theorem mersenne_exception_weights_131071 : ∀ p ∈ mersenneExceptions, 1 ≤ weight131071 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight131071, weight43783, weightThird, weight, b7With43783, b13With43783,
      b43783, b127Sharp, b430783, ratio]

/-- The 43783 branch requires the Mersenne prime 131071. -/
theorem mem_131071_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 131071 ∈ P := by
  classical
  by_contra hn131071
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hn53887 : 53887 ∉ P := fun hp => (by decide : ¬ (43783 : ℕ) = 53887)
    (F3 421 (by norm_num) (by decide) (by decide) 43783 h43783P 53887 hp (by decide) (by decide))
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight131071 p ∧
      weight131071 p ≤ ratio p :=
    fun p hp => weight_131071_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
      (fun heq => hn131071 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight131071 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight131071 p ≤ weight131071 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · rw [heq]
        norm_num [weight131071, b127Sharp, b430783]
      · exact far_step (c := 127) (N := 1000000) (by decide) hfar hwp
          (by norm_num [weight131071, b127Sharp, b430783])
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 2584697) (by decide)
        (supplier_430783_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [weight131071, b430783])
    by_cases h524287 : c = 524287
    · subst c
      exact (hne (by norm_num [weight131071, ratio])).elim
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight131071, weight43783, weightThird, b211Third, b421Third]
    by_cases h421 : c = 421
    · subst c
      have hfar := supplier_421_kept_large hP hzP E hm4 hm he h127P h421P h3391P h6781P hn53887 hp hd hmin
      exact far_step (c := 421) (N := 862207) (by decide) hfar hwp
        (by norm_num [weight131071, weight43783, weightThird, b421Third])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weight131071, weight43783, weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [weight131071, weight43783, weightThird, weight, b6781])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    have h131071 : c ≠ 131071 := fun heq => hn131071 (heq ▸ hc)
    exact (hne (by simp [weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h430783])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight131071 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight131071 x ∧
      weight131071 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight131071 x ≤ mersenneCap131071 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_131071
  have hWeq : ∀ x ∈ L.filter (fun x => 53 ∣ x + 1), weight131071 x = weightThird x := by
    intro x hx
    obtain ⟨hxL, hx53⟩ := Finset.mem_filter.mp hx
    have hn7 : x ≠ 7 := fun heq => (by decide : ¬ 53 ∣ 7 + 1) (heq ▸ hx53)
    have hn13 : x ≠ 13 := fun heq => (by decide : ¬ 53 ∣ 13 + 1) (heq ▸ hx53)
    have hn43783 : x ≠ 43783 := fun heq => (by decide : ¬ 53 ∣ 43783 + 1) (heq ▸ hx53)
    have hn131071 : x ≠ 131071 := fun heq => (by decide : ¬ 53 ∣ 131071 + 1) (heq ▸ hx53)
    have hn524287 : x ≠ 524287 := fun heq => (by decide : ¬ 53 ∣ 524287 + 1) (heq ▸ hx53)
    have hn127 : x ≠ 127 := fun heq => (by decide : ¬ 53 ∣ 127 + 1) (heq ▸ hx53)
    have hn430783 : x ≠ 430783 := by
      intro heq
      have hd : 127 ∣ x + 1 := heq.symm ▸ (by decide : 127 ∣ 430783 + 1)
      exact (by decide : (127 : ℕ) ≠ 53) (hf x hxL 127 (by norm_num) (by decide) hd)
    simp [weight131071, weight43783, hn7, hn13, hn43783, hn131071, hn524287, hn127, hn430783]
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight131071 x ≤ leafCapThird := by
    rw [Finset.prod_congr rfl hWeq]
    apply leaf_cap_third
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · intro x hx
      rw [← hWeq x hx]
      exact hβ x (Finset.mem_filter.mp hx).1
  have hC0 : 0 ≤ mersenneCap131071 := by
    norm_num [mersenneCap131071, mersenneExceptions, Finset.prod_insert, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783]
  have hD0 : 0 ≤ leafCapThird := by
    norm_num [leafCapThird, leafExceptions, Finset.prod_insert, leafTail, weightThird, weight, ratio, b211Third, b421Third, b3391, b6781, b13567]
  have hX : ∏ x ∈ L, weight131071 x ≤ mersenneCap131071 * leafCapThird := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCap131071 * leafCapThird) < 2 := by
    norm_num [mersenneCap131071, mersenneExceptions, leafCapThird, leafExceptions, leafTail,
      Finset.prod_insert, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b211Third, b421Third,
      b3391, b6781, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 131071. -/
theorem large_h2_divisor_131071_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 131071 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 131071 (mem_131071_of_mem_43783 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)


private theorem small_supplier_powers_of_mem_43783 {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hk : p + 1 = q * k) (hlim : k < 104)
    (hq : 14 < q) (hqodd : q % 2 = 1) (hnq : ¬ q ∣ 43783 + 1) :
    ∃ i j, i ≤ 6 ∧ j ≤ 1 ∧ k = 2 ^ i * 53 ^ j := by
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hq2 : ¬ 2 ∣ q := by clear * - hqodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hq2
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left q
    have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp hcd
    have h2c := (hc.odd_of_ne_two hc2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hck
    have hchi := Nat.le_of_dvd hkpos h2c
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      clear * - hcut hchi hlim
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      clear * - hcCore hchi hlim
      omega
    have hdiv : q ∣ p + 1 := ⟨k, hk⟩
    rcases hcEq with rfl | rfl | rfl | rfl
    · have h6 := Nat.le_of_dvd (by decide : 0 < 5 + 1) ((h3src p hp hcd) ▸ hdiv)
      omega
    · exact h5no p hp hcd
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hcd (by decide)
      have h14 := Nat.le_of_dvd (by decide : 0 < 13 + 1) (hEq ▸ hdiv)
      omega
    · have hEq := F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783 hcd (by decide)
      exact hnq (hEq ▸ hdiv)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 6 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 104 ≤ 2 ^ 7).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 1 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 104 ≤ 53 ^ 2).trans (hform ▸ hbig))
  exact ⟨i, j, hi, hj, hform⟩

/-- In the 43783 branch the first small supplier of 6781 is 216991. -/
theorem supplier_6781_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 6781 ∣ p + 1) :
    p = 216991 ∨ 700000 ≤ p := by
  by_cases hlarge : 700000 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 104 := by clear * - hk hlarge; omega
  obtain ⟨i, j, hi, hj, hform⟩ := small_supplier_powers_of_mem_43783 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hk hlim (by decide) (by decide) (by decide)
  have hpEq : p = 6781 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hPr ⊢
  clear * - hPr hi hj hlim
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hPr
  all_goals decide

/-- In the 43783 branch the first small supplier of 131071 is 4194271. -/
theorem supplier_131071_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 131071 ∣ p + 1) :
    p = 4194271 ∨ 13631383 ≤ p := by
  by_cases hlarge : 13631383 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 104 := by clear * - hk hlarge; omega
  obtain ⟨i, j, hi, hj, hform⟩ := small_supplier_powers_of_mem_43783 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hk hlim (by decide) (by decide) (by decide)
  have hpEq : p = 131071 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hPr ⊢
  clear * - hPr hi hj hlim
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hPr
  all_goals decide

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


private def b421Fixed : ℚ := 422 / 421
private def b211Fixed : ℚ := (212 / 211) * b421Fixed
private def b6781Far : ℚ := (6782 / 6781) * (700001 / 699999)
private def b3391Far : ℚ := (3392 / 3391) * b6781Far
private def b131071Next : ℚ := (131072 / 131071) * (4194272 / 4194270)

private def weight216991 (p : ℕ) : ℚ :=
  if p = 421 then b421Fixed else if p = 211 then b211Fixed else
    if p = 6781 then b6781Far else if p = 3391 then b3391Far else
    if p = 131071 then b131071Next else weight131071 p

private theorem weight_216991_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weight216991 p ∧ weight216991 p ≤ ratio p := by
  by_cases h421 : p = 421
  · subst p; norm_num [weight216991, ratio, b421Fixed]
  by_cases h211 : p = 211
  · subst p; norm_num [weight216991, ratio, b211Fixed, b421Fixed]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weight216991, ratio, b6781Far]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weight216991, ratio, b3391Far, b6781Far]
  by_cases h131071 : p = 131071
  · subst p; norm_num [weight216991, ratio, b131071Next]
  simpa only [weight216991, if_neg h421, if_neg h211, if_neg h6781, if_neg h3391, if_neg h131071]
    using weight_131071_bounds hp h31 h8191 h131071

private def mersenneCap216991 : ℚ :=
  (∏ p ∈ mersenneExceptions, weight216991 p) * (536870912 / 536870911)
private def leafCap216991 : ℚ := (∏ p ∈ leafExceptions, weight216991 p) * leafTail

private theorem mersenne_exception_weights_216991 : ∀ p ∈ mersenneExceptions, 1 ≤ weight216991 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight216991, weight131071, weight43783, weightThird, weight, b7With43783, b13With43783,
      b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_216991 : ∀ p ∈ leafExceptions, 1 ≤ weight216991 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weight216991, weight131071, weight43783, weightThird, weight, b211Fixed, b421Fixed,
      b3391Far, b6781Far, b13567, ratio]

/-- The 43783 branch requires 216991, the first simple supplier of 6781. -/
theorem mem_216991_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 216991 ∈ P := by
  classical
  by_contra hn216991
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight216991 p ∧
      weight216991 p ≤ ratio p :=
    fun p hp => weight_216991_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight216991 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weight216991 p ≤ weight216991 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · rw [heq]
        norm_num [weight216991, weight131071, b127Sharp, b430783]
      · exact far_step (c := 127) (N := 1000000) (by decide) hfar hwp
          (by norm_num [weight216991, weight131071, b127Sharp, b430783])
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 2584697) (by decide)
        (supplier_430783_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [weight216991, weight131071, b430783])
    by_cases h524287 : c = 524287
    · subst c
      exact (hne (by norm_num [weight216991, weight131071, ratio])).elim
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weight216991, b3391Far, b6781Far]
    by_cases h6781 : c = 6781
    · subst c
      rcases supplier_6781_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · exact (hn216991 (heq ▸ hp)).elim
      · exact far_step (c := 6781) (N := 700000) (by decide) hfar hwp
          (by norm_num [weight216991, b6781Far])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h430783])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weight216991 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weight216991 x ∧
      weight216991 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weight216991 x ≤ mersenneCap216991 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_216991
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weight216991 x ≤ leafCap216991 := by
    apply leaf_cap_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_216991
  have hC0 : 0 ≤ mersenneCap216991 := by
    norm_num [mersenneCap216991, mersenneExceptions, Finset.prod_insert, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCap216991 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weight216991 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_216991 x hx)
    exact mul_nonneg hD (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weight216991 x ≤ mersenneCap216991 * leafCap216991 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCap216991 * leafCap216991) < 2 := by
    norm_num [mersenneCap216991, mersenneExceptions, leafCap216991, leafExceptions, leafTail,
      Finset.prod_insert, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Far, b6781Far, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 216991. -/
theorem large_h2_divisor_216991_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 216991 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 216991 (mem_216991_of_mem_43783 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)



private def b127Without430783 : ℚ := (128 / 127) * (1500001 / 1499999)

private def weightWithout430783And524287 (p : ℕ) : ℚ :=
  if p = 127 then b127Without430783 else if p = 524287 then 1 else
    if p = 6781 then b6781 else if p = 3391 then b3391 else weight216991 p

private theorem weight_without_430783_and_524287_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ weightWithout430783And524287 p ∧ weightWithout430783And524287 p ≤ ratio p := by
  by_cases h127 : p = 127
  · subst p; norm_num [weightWithout430783And524287, ratio, b127Without430783]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weightWithout430783And524287, ratio, b6781]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightWithout430783And524287, ratio, b3391, b6781]
  simpa only [weightWithout430783And524287, if_neg h127, if_neg h524287, if_neg h6781, if_neg h3391]
    using weight_216991_bounds hp h31 h8191

private def mersenneCapWithout430783And524287 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout430783And524287 p) * (536870912 / 536870911)

private def leafCapWithout430783And524287 : ℚ :=
  (∏ p ∈ leafExceptions, weightWithout430783And524287 p) * leafTail

private theorem mersenne_exception_weights_without_430783_and_524287 :
    ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout430783And524287 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Without430783, b131071Next, ratio]

private theorem leaf_exception_weights_without_430783_and_524287 :
    ∀ p ∈ leafExceptions, 1 ≤ weightWithout430783And524287 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783,
      weightThird, weight, b211Fixed, b421Fixed, b3391, b6781, b13567, ratio]

/-- The 43783 branch requires 430783 or 524287. -/
theorem mem_430783_or_524287_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 430783 ∈ P ∨ 524287 ∈ P := by
  classical
  by_contra! hn
  obtain ⟨hn430783, hn524287⟩ := hn
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout430783And524287 p ∧
      weightWithout430783And524287 p ≤ ratio p :=
    fun p hp => weight_without_430783_and_524287_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
      (fun heq => hn524287 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout430783And524287 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout430783And524287 p ≤ weightWithout430783And524287 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_sharp_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · exact (hn430783 (heq ▸ hp)).elim
      · exact far_step (c := 127) (N := 1500000) (by decide) hfar hwp
          (by norm_num [weightWithout430783And524287, b127Without430783])
    have h430783 : c ≠ 430783 := fun heq => hn430783 (heq ▸ hc)
    have h524287 : c ≠ 524287 := fun heq => hn524287 (heq ▸ hc)
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout430783And524287, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout430783And524287, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout430783And524287, weight216991, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      have hfar : 216991 ≤ p := by
        rcases supplier_6781_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 6781) (N := 216991) (by decide) hfar hwp
        (by norm_num [weightWithout430783And524287, b6781])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout430783And524287, weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout430783And524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h430783])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout430783And524287 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout430783And524287 x ∧
      weightWithout430783And524287 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout430783And524287 x ≤ mersenneCapWithout430783And524287 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_430783_and_524287
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout430783And524287 x ≤ leafCapWithout430783And524287 := by
    apply leaf_cap_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_430783_and_524287
  have hC0 : 0 ≤ mersenneCapWithout430783And524287 := by
    norm_num [mersenneCapWithout430783And524287, mersenneExceptions, Finset.prod_insert, weightWithout430783And524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Without430783, b131071Next]
  have hD0 : 0 ≤ leafCapWithout430783And524287 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout430783And524287 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_430783_and_524287 x hx)
    exact mul_nonneg hD (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightWithout430783And524287 x ≤ mersenneCapWithout430783And524287 * leafCapWithout430783And524287 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCapWithout430783And524287 * leafCapWithout430783And524287) < 2 := by
    norm_num [mersenneCapWithout430783And524287, mersenneExceptions, leafCapWithout430783And524287, leafExceptions, leafTail,
      Finset.prod_insert, weightWithout430783And524287, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Without430783, b131071Next, b211Fixed,
      b421Fixed, b3391, b6781, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 430783 or 524287. -/
theorem large_h2_divisor_430783_or_524287_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 430783 ∣ n ∨ 524287 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact Or.imp (dvd_of_mem 430783) (dvd_of_mem 524287)
    (mem_430783_or_524287_of_mem_43783 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)


private theorem narrow_supplier_cases {m e p q t : ℕ} {P : Finset ℕ} {ok : ℕ → Prop}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : q ∣ p + 1)
    (hq : 14 < q) (hqodd : q % 2 = 1) (hnq : ¬ q ∣ 43783 + 1)
    (ht : t ≤ 104) (hsmall : p < q * t - 1)
    (hcheck : ∀ i j, i ≤ 6 → j ≤ 1 → 2 ^ i * 53 ^ j < t →
      (q * (2 ^ i * 53 ^ j) - 1).Prime → ok (q * (2 ^ i * 53 ^ j) - 1)) : ok p := by
  obtain ⟨k, hk⟩ := hd
  have hklt : k < t := by
    have hmul : q * k < q * t := by rw [← hk]; omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨i, j, hi, hj, hform⟩ := small_supplier_powers_of_mem_43783 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hk (lt_of_lt_of_le hklt ht) hq hqodd hnq
  have hpEq : p = q * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact hpEq.symm ▸ hcheck i j hi hj (hform ▸ hklt) (hpEq ▸ (hP p hp).1)

/-- A simple supplier of 216991 is 433981 or at least 6943711. -/
theorem supplier_216991_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 216991 ∣ p + 1) :
    p = 433981 ∨ 6943711 ≤ p := by
  by_cases hlarge : 6943711 ≤ p
  · exact Or.inr hlarge
  left
  exact narrow_supplier_cases (q := 216991) (p := p) (t := 32) (ok := fun x => x = 433981)
    hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783 hp hd
    (by decide) (by decide) (by decide) (by decide) (Nat.lt_of_not_ge hlarge) (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr
      all_goals decide)

/-- An odd prime supplying 524287 is 1048573 or at least 3145721. -/
theorem supplier_524287_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 524287 ∣ p + 1) : p = 1048573 ∨ 3145721 ≤ p := by
  by_cases hlarge : 3145721 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hlim : k < 6 := by clear * - hk hlarge; omega
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have htwo : 2 ∣ p + 1 := by clear * - hodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hc : k = 2 ∨ k = 4 := by clear * - hkpos hlim hkEven; omega
  rcases hc with rfl | rfl
  · norm_num at hk; omega
  · have hpEq : p = 2097147 := by norm_num at hk; omega
    exact (not_prime_of_factor (d := 3) (by decide) (by decide) (by decide) (hpEq ▸ hp)).elim

/-- In this branch any simple supplier of 1048573 is at least 20971459. -/
theorem supplier_1048573_lower_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 1048573 ∣ p + 1) : 20971459 ≤ p := by
  by_contra! hsmall
  exact narrow_supplier_cases (t := 20) (ok := fun _ => False) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hd (by decide) (by decide) (by decide) (by decide) hsmall (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

private theorem exponent_ge_26 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (h3391 : 3391 ∈ P) (h43783 : 43783 ∈ P) (h131071 : 131071 ∈ P) : 26 ≤ m := by
  let S : Finset ℕ := {3391, 43783, 131071}
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hdivS : 2 ^ 26 ∣ ∏ p ∈ S, (p + 1) := by
    norm_num [S, Finset.prod_insert, Finset.prod_singleton]
  have hdivP := hdivS.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
  have h53even : 2 ∣ 1 + 53 ^ e := by
    have h53odd : Odd (53 ^ e) := (show Odd (53 : ℕ) by decide).pow
    obtain ⟨k, hk⟩ := h53odd
    exact ⟨k + 1, by omega⟩
  have hdiv : 2 ^ (26 + 1) ∣ 2 ^ (m + 1) * (53 ^ e * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← E, mul_assoc, pow_succ, mul_comm (2 ^ 26) 2]
    exact (mul_dvd_mul h53even hdivP).mul_left _
  have hno_two : ¬ 2 ∣ 53 ^ e * ∏ p ∈ P, p := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 2 ∣ (53 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hdp).symm
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr hno_two).pow_left (26 + 1)
  have hpower : 2 ^ (26 + 1) ∣ 2 ^ (m + 1) := hcop.dvd_of_dvd_mul_right hdiv
  have h := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hpower
  omega

private def b1048573 : ℚ := (1048574 / 1048573) * (20971460 / 20971458)
private def b524287 : ℚ := (524288 / 524287) * b1048573
private def b216991Far : ℚ := (216992 / 216991) * (6943712 / 6943710)
private def b6781Without433981 : ℚ := (6782 / 6781) * b216991Far
private def b3391Without433981 : ℚ := (3392 / 3391) * b6781Without433981

private def weightWithout433981 (p : ℕ) : ℚ :=
  if p = 1048573 then b1048573 else if p = 524287 then b524287 else
    if p = 216991 then b216991Far else if p = 6781 then b6781Without433981 else
    if p = 3391 then b3391Without433981 else weight216991 p

private theorem weight_without_433981_bounds {p : ℕ} (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightWithout433981 p ∧ weightWithout433981 p ≤ ratio p := by
  by_cases h1048573 : p = 1048573
  · subst p; norm_num [weightWithout433981, ratio, b1048573]
  by_cases h524287 : p = 524287
  · subst p; norm_num [weightWithout433981, ratio, b524287, b1048573]
  by_cases h216991 : p = 216991
  · subst p; norm_num [weightWithout433981, ratio, b216991Far]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weightWithout433981, ratio, b6781Without433981, b216991Far]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightWithout433981, ratio, b3391Without433981, b6781Without433981, b216991Far]
  simpa only [weightWithout433981, if_neg h1048573, if_neg h524287,
    if_neg h216991, if_neg h6781, if_neg h3391] using weight_216991_bounds hp h31 h8191

private def mersenneCapWithout433981 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout433981 p) * (536870912 / 536870911)

private def leafCapWithout433981 : ℚ := (∏ p ∈ leafExceptions, weightWithout433981 p) * leafTail

private theorem mersenne_exception_weights_without_433981 : ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout433981 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout433981, weight216991, weight131071, weight43783, weightThird, weight,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b524287, b1048573, ratio]

private theorem leaf_exception_weights_without_433981 : ∀ p ∈ leafExceptions, 1 ≤ weightWithout433981 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout433981, weight216991, weight131071, weight43783, weightThird, weight, b211Fixed, b421Fixed,
      b3391Without433981, b6781Without433981, b216991Far, b13567, ratio]

/-- The 43783 branch requires 433981, the first simple supplier of 216991. -/
theorem mem_433981_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 433981 ∈ P := by
  classical
  by_contra hn433981
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h131071P := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have hm26 := exponent_ge_26 hP E h3391P h43783P h131071P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout433981 p ∧
      weightWithout433981 p ≤ ratio p :=
    fun p hp => weight_without_433981_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout433981 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout433981 p ≤ weightWithout433981 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout433981, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout433981, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout433981, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout433981, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · rw [heq]
        norm_num [weightWithout433981, weight216991, weight131071, b127Sharp, b430783]
      · exact far_step (c := 127) (N := 1000000) (by decide) hfar hwp
          (by norm_num [weightWithout433981, weight216991, weight131071, b127Sharp, b430783])
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 2584697) (by decide)
        (supplier_430783_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [weightWithout433981, weight216991, weight131071, b430783])
    by_cases h524287 : c = 524287
    · subst c
      rcases supplier_524287_cases (hP p hp).1 (hP p hp).2 hd with heq | hfar
      · rw [heq]
        norm_num [weightWithout433981, b524287, b1048573]
      · exact far_step (c := 524287) (N := 3145721) (by decide) hfar hwp
          (by norm_num [weightWithout433981, b524287, b1048573])
    by_cases h1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 20971459) (by decide)
        (supplier_1048573_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout433981, b1048573])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout433981, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout433981, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout433981, weight216991, b3391Without433981, b6781Without433981, b216991Far]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightWithout433981, b6781Without433981, b216991Far]
    by_cases h216991 : c = 216991
    · subst c
      rcases supplier_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · exact (hn433981 (heq ▸ hp)).elim
      · exact far_step (c := 216991) (N := 6943711) (by decide) hfar hwp
          (by norm_num [weightWithout433981, b216991Far])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout433981, weight216991, b131071Next, b524287, b1048573])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout433981, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h430783, h216991, h1048573])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout433981 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout433981 x ∧
      weightWithout433981 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout433981 x ≤ mersenneCapWithout433981 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_433981
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout433981 x ≤ leafCapWithout433981 := by
    apply leaf_cap_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_433981
  have hC0 : 0 ≤ mersenneCapWithout433981 := by
    norm_num [mersenneCapWithout433981, mersenneExceptions, Finset.prod_insert, weightWithout433981, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b524287, b1048573]
  have hD0 : 0 ≤ leafCapWithout433981 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout433981 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_433981 x hx)
    exact mul_nonneg hD (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightWithout433981 x ≤ mersenneCapWithout433981 * leafCapWithout433981 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCapWithout433981 * leafCapWithout433981) < 2 := by
    norm_num [mersenneCapWithout433981, mersenneExceptions, leafCapWithout433981, leafExceptions, leafTail,
      Finset.prod_insert, weightWithout433981, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Without433981, b6781Without433981, b216991Far, b13567, b524287, b1048573]
  exact table_close hm26 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 433981. -/
theorem large_h2_divisor_433981_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 433981 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 433981 (mem_433981_of_mem_43783 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)



/-- A simple supplier of 433981 is at least 3471847 in this branch. -/
theorem supplier_433981_lower_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 433981 ∣ p + 1) : 3471847 ≤ p := by
  by_contra! hsmall
  exact narrow_supplier_cases (t := 8) (ok := fun _ => False) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hd (by decide) (by decide) (by decide) (by decide) hsmall (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

private def b433981 : ℚ := (433982 / 433981) * (3471848 / 3471846)
private def b216991Sharp : ℚ := (216992 / 216991) * b433981
private def b6781Sharp : ℚ := (6782 / 6781) * b216991Sharp
private def b3391Sharp : ℚ := (3392 / 3391) * b6781Sharp

private def weightWithout524287 (p : ℕ) : ℚ :=
  if p = 524287 then 1 else if p = 433981 then b433981 else if p = 216991 then b216991Sharp else
    if p = 6781 then b6781Sharp else if p = 3391 then b3391Sharp else weight216991 p

private theorem weight_without_524287_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ weightWithout524287 p ∧ weightWithout524287 p ≤ ratio p := by
  by_cases h433981 : p = 433981
  · subst p; norm_num [weightWithout524287, ratio, b433981]
  by_cases h216991 : p = 216991
  · subst p; norm_num [weightWithout524287, ratio, b216991Sharp, b433981]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weightWithout524287, ratio, b6781Sharp, b216991Sharp, b433981]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightWithout524287, ratio, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
  simpa only [weightWithout524287, if_neg h524287, if_neg h433981, if_neg h216991, if_neg h6781,
    if_neg h3391] using weight_216991_bounds hp h31 h8191

private def mersenneCapWithout524287 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout524287 p) * (536870912 / 536870911)

private def leafCapWithout524287 : ℚ := (∏ p ∈ leafExceptions, weightWithout524287 p) * leafTail

private theorem mersenne_exception_weights_without_524287 : ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout524287 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout524287, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_without_524287 : ∀ p ∈ leafExceptions, 1 ≤ weightWithout524287 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight,
      b211Fixed, b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, ratio]

/-- The 43783 branch requires the Mersenne prime 524287. -/
theorem mem_524287_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 524287 ∈ P := by
  classical
  by_contra hn524287
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h433981P := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout524287 p ∧
      weightWithout524287 p ≤ ratio p :=
    fun p hp => weight_without_524287_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
      (fun heq => hn524287 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout524287 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout524287 p ≤ weightWithout524287 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout524287, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout524287, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout524287, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · rw [heq]
        norm_num [weightWithout524287, weight216991, weight131071, b127Sharp, b430783]
      · exact far_step (c := 127) (N := 1000000) (by decide) hfar hwp
          (by norm_num [weightWithout524287, weight216991, weight131071, b127Sharp, b430783])
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 2584697) (by decide)
        (supplier_430783_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [weightWithout524287, weight216991, weight131071, b430783])
    have h524287 : c ≠ 524287 := fun heq => hn524287 (heq ▸ hc)
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout524287, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout524287, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout524287, weight216991, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightWithout524287, b6781Sharp, b216991Sharp, b433981]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (by norm_num) (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [weightWithout524287, b216991Sharp, b433981]
    by_cases h433981 : c = 433981
    · subst c
      exact far_step (c := 433981) (N := 3471847) (by decide)
        (supplier_433981_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout524287, b433981])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout524287, weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h430783, h216991, h433981])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout524287 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout524287 x ∧
      weightWithout524287 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout524287 x ≤ mersenneCapWithout524287 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_524287
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout524287 x ≤ leafCapWithout524287 := by
    apply leaf_cap_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_524287
  have hC0 : 0 ≤ mersenneCapWithout524287 := by
    norm_num [mersenneCapWithout524287, mersenneExceptions, Finset.prod_insert, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCapWithout524287 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout524287 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_524287 x hx)
    exact mul_nonneg hD (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightWithout524287 x ≤ mersenneCapWithout524287 * leafCapWithout524287 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 4 : ℕ) : ℚ) / ((53 ^ 4 : ℕ) : ℚ)) *
      (mersenneCapWithout524287 * leafCapWithout524287) < 2 := by
    norm_num [mersenneCapWithout524287, mersenneExceptions, leafCapWithout524287, leafExceptions, leafTail,
      Finset.prod_insert, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 524287. -/
theorem large_h2_divisor_524287_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 524287 ∣ n := by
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
  have he4 : 4 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 524287 (mem_524287_of_mem_43783 hP hzP E h4 ha22 he4 h127 h421 h3391 h6781 h43783)




/-- In the 43783 branch a simple supplier of 127 is 430783 or at least 3400000. -/
theorem supplier_127_3400000_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 430783 ∨ 3400000 ≤ p := by
  by_cases hlarge : 3400000 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hlim : k < 27000 := by clear * - hk hlarge; omega
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have h216991 := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left 127
    have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp hcd
    have h2c := (hc.odd_of_ne_two hc2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hck
    have hchi := Nat.le_of_dvd hkpos h2c
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      clear * - hcut hchi hlim
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 127 ∨ c = 211 ∨ c = 421 ∨ c = 3391 ∨ c = 6781 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      clear * - hcCore hchi hlim
      omega
    have hd : 127 ∣ p + 1 := ⟨k, hk⟩
    rcases hcEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 127 ∣ 5 + 1) ((h3src p hp hcd) ▸ hd)
    · exact h5no p hp hcd
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 13 + 1) (hEq ▸ hd)
    · have hEq := F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 43783 + 1) (hEq ▸ hd)
    · exact F6 127 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ Nat.mul_dvd_mul_left 127 hck)
    · have hEq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 421 + 1) (hEq ▸ hd)
    · have hEq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 43783 + 1) (hEq ▸ hd)
    · have hEq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 6781 + 1) (hEq ▸ hd)
    · have hEq := F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 216991 + 1) (hEq ▸ hd)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 14 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 27000 ≤ 2 ^ 15).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 27000 ≤ 53 ^ 3).trans (hform ▸ hbig))
  have hpEq : p = 127 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPr ⊢
  clear * - hi hj hlim hpPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr
  all_goals decide

private def b127VeryFar : ℚ := (128 / 127) * (3400001 / 3399999)

private def weightWithout430783 (p : ℕ) : ℚ :=
  if p = 127 then b127VeryFar else if p = 524287 then b524287 else
    if p = 1048573 then b1048573 else weightWithout524287 p

private theorem weight_without_430783_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightWithout430783 p ∧ weightWithout430783 p ≤ ratio p := by
  by_cases h127 : p = 127
  · subst p; norm_num [weightWithout430783, ratio, b127VeryFar]
  by_cases h524287 : p = 524287
  · subst p; norm_num [weightWithout430783, ratio, b524287, b1048573]
  by_cases h1048573 : p = 1048573
  · subst p; norm_num [weightWithout430783, ratio, b1048573]
  simpa only [weightWithout430783, if_neg h127, if_neg h524287, if_neg h1048573] using
    weight_without_524287_bounds hp h31 h8191 h524287

private def mersenneCapWithout430783 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout430783 p) * (536870912 / 536870911)

private def leafCapWithout430783 : ℚ := (∏ p ∈ leafExceptions, weightWithout430783 p) * leafTail

private theorem mersenne_exception_weights_without_430783 : ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout430783 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_without_430783 : ∀ p ∈ leafExceptions, 1 ≤ weightWithout430783 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight,
      b211Fixed, b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, ratio]

/-- The 43783 branch requires the simple prime 430783 when e ≥ 32. -/
theorem mem_430783_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he32 : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 430783 ∈ P := by
  classical
  by_contra hn430783
  have he : 4 ≤ e := by omega
  have h131071P := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have hm26 := exponent_ge_26 hP E h3391P h43783P h131071P
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h433981P := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout430783 p ∧
      weightWithout430783 p ≤ ratio p :=
    fun p hp => weight_without_430783_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout430783 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout430783 p ≤ weightWithout430783 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_3400000_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · exact (hn430783 (heq ▸ hp)).elim
      · exact far_step (c := 127) (N := 3400000) (by decide) hfar hwp
          (by norm_num [weightWithout430783, b127VeryFar])
    have h430783 : c ≠ 430783 := fun heq => hn430783 (heq ▸ hc)
    by_cases h524287 : c = 524287
    · subst c
      rcases supplier_524287_cases (hP p hp).1 (hP p hp).2 hd with heq | hfar
      · rw [heq]
        norm_num [weightWithout430783, b524287, b1048573]
      · exact far_step (c := 524287) (N := 3145721) (by decide) hfar hwp
          (by norm_num [weightWithout430783, b524287, b1048573])
    by_cases h1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 20971459) (by decide)
        (supplier_1048573_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout430783, b1048573])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, b6781Sharp, b216991Sharp, b433981]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (by norm_num) (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, b216991Sharp, b433981]
    by_cases h433981 : c = 433981
    · subst c
      exact far_step (c := 433981) (N := 3471847) (by decide)
        (supplier_433981_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, b433981])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout430783, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h1048573, h430783, h216991, h433981])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout430783 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout430783 x ∧
      weightWithout430783 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout430783 x ≤ mersenneCapWithout430783 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_430783
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout430783 x ≤ leafCapWithout430783 := by
    apply leaf_cap_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_430783
  have hC0 : 0 ≤ mersenneCapWithout430783 := by
    norm_num [mersenneCapWithout430783, mersenneExceptions, Finset.prod_insert, weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCapWithout430783 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout430783 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_430783 x hx)
    exact mul_nonneg hD (by norm_num [leafTail])
  have hX : ∏ x ∈ L, weightWithout430783 x ≤ mersenneCapWithout430783 * leafCapWithout430783 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (mersenneCapWithout430783 * leafCapWithout430783) < 2 := by
    norm_num [mersenneCapWithout430783, mersenneExceptions, leafCapWithout430783, leafExceptions, leafTail,
      Finset.prod_insert, weightWithout430783, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567]
  exact table_close hm26 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he32)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 430783. -/
theorem large_h2_divisor_430783_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 430783 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 430783 (mem_430783_of_mem_43783 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h43783)




private theorem no_geometric_divisor_of_odd_period {q a k t : ℕ}
    (hq : 2 < q) (ht : Odd t) (hperiod : (a ^ t) % q = 1 % q) :
    ¬ q ∣ a ^ k + 1 := by
  intro hd
  have hmod := (ZMod.natCast_eq_zero_iff (a ^ k + 1) q).mpr hd
  push_cast at hmod
  have hneg : (a : ZMod q) ^ k = -1 := eq_neg_of_add_eq_zero_left hmod
  have hper : (a : ZMod q) ^ t = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (a ^ t) 1 q).mpr hperiod
  have hpower : (((a : ZMod q) ^ k) ^ t) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hper, one_pow]
  rw [hneg, ht.neg_pow, one_pow] at hpower
  have htwo : (2 : ZMod q) = 0 := calc
    (2 : ZMod q) = 1 + 1 := by norm_num
    _ = -1 + 1 := congrArg (fun r : ZMod q => r + 1) hpower.symm
    _ = 0 := neg_add_cancel _
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide)
    ((ZMod.natCast_eq_zero_iff 2 q).mp htwo))

private theorem supply_of_balance {m e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hq : q ∈ P) (hq53 : q ≠ 53)
    (hTwo : ¬ q ∣ 2 ^ m + 1) (hOther : ¬ q ∣ 53 ^ e + 1) :
    ∃! p : ℕ, p ∈ P ∧ q ∣ p + 1 := by
  have hpq := (hP q hq).1
  have hprod := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left (2 ^ (m + 1) * 53 ^ e)
  rw [← E] at hprod
  obtain hgeom | hprod := hpq.dvd_mul.mp hprod
  · obtain htwo | hother := hpq.dvd_mul.mp hgeom
    · exact (hTwo htwo).elim
    · exact (hOther (by simpa only [Nat.add_comm] using hother)).elim
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hpq.prime _).mp hprod
    have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) := fun c hc hcd =>
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    exact ⟨p, ⟨hp, hd⟩, fun r hr =>
      F3 q hpq (hP q hq).2 (Finset.notMem_singleton.mpr hq53) r hr.1 p hp hr.2 hd⟩

/-- A simple prime supplying 430783 is at least 44801431. -/
theorem supplier_430783_lower_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 430783 ∣ p + 1) : 44801431 ≤ p := by
  by_contra! hsmall
  exact narrow_supplier_cases (t := 104) (ok := fun _ => False) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hd (by decide) (by decide) (by decide) (by decide) hsmall (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

/-- 430783 has a unique simple supplier at least 44801431 in this branch. -/
theorem simple_supplier_of_430783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : ∃! p : ℕ, p ∈ P ∧ 430783 ∣ p + 1 ∧ 44801431 ≤ p := by
  have hq := mem_430783_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have htwo := no_geometric_divisor_of_odd_period (q := 430783) (a := 2)
    (k := m) (t := 215391) (by decide) (by decide) (by decide +kernel)
  have hother := no_geometric_divisor_of_odd_period (q := 430783) (a := 53)
    (k := e) (t := 215391) (by decide) (by decide) (by decide +kernel)
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E hq (by decide) htwo hother
  have hbound := supplier_430783_lower_of_mem_43783 hP hzP E hm4 hm (by omega)
    h127 h421 h3391 h6781 h43783 hp hd
  exact ⟨p, ⟨hp, hd, hbound⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩

/-- The next possible simple supplier of 524287 after 1048573 is at least 16777183. -/
theorem supplier_524287_sharp_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 524287 ∣ p + 1) :
    p = 1048573 ∨ 16777183 ≤ p := by
  by_cases hlarge : 16777183 ≤ p
  · exact Or.inr hlarge
  left
  exact narrow_supplier_cases (t := 32) (ok := fun x => x = 1048573) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hd (by decide) (by decide) (by decide) (by decide)
    (Nat.lt_of_not_ge hlarge) (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr
      all_goals decide)

/-- The unique simple supplier of 524287 is 1048573 or at least 16777183. -/
theorem simple_supplier_of_524287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 524287 ∣ p + 1 ∧ (p = 1048573 ∨ 16777183 ≤ p) := by
  have hq := mem_524287_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have htwo := no_geometric_divisor_of_odd_period (q := 524287) (a := 2)
    (k := m) (t := 19) (by decide) (by decide) (by decide +kernel)
  have hother := no_geometric_divisor_of_odd_period (q := 524287) (a := 53)
    (k := e) (t := 37449) (by decide) (by decide) (by decide +kernel)
  obtain ⟨p, ⟨hp, hd⟩, hu⟩ := supply_of_balance hP E hq (by decide) htwo hother
  have hbound := supplier_524287_sharp_of_mem_43783 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hd
  exact ⟨p, ⟨hp, hd, hbound⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩


private theorem small_leaf_values_4 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 4)
    (hp : (2 ^ k * 53 ^ 4 - 1).Prime) : 2 ^ k * 53 ^ 4 - 1 ∈ leafExceptions := by
  interval_cases k <;> norm_num at hp

private def leafTailSharp : ℚ :=
  (55574528 / 55574526) * ((46022656 / 46022654) *
    ((76225024 / 76225022) * ((126247696 / 126247694) * (53 ^ 5 / (53 ^ 5 - 3)))))

/-- Bound leaves outside the named finite exceptions by separating their
first four 53-adic exponent fibers. -/
private theorem leaf_tail_sharp_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ leafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailSharp := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 5
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 5)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ leafExceptions) (hpos : 3 ≤ 2 ^ s * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 53 ^ j : ℕ) : ℚ) / (((2 ^ s * 53 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 5 = j at hgj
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
  have h4 := hL (j := 4) (s := 4) (by decide) (fun _ => small_leaf_values_4) (by decide)
  have h5 : ∏ x ∈ D 5, ratio x ≤ (53 : ℚ) ^ 5 / ((53 : ℚ) ^ 5 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 5 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 5 = 5 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le

  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5
  have h45 := mul_le_mul h4 h5 (hn 5) (by norm_num)
  have h345 := mul_le_mul h3 h45 (mul_nonneg (hn 4) (hn 5)) (by norm_num)
  have h2345 := mul_le_mul h2 h345 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5))) (by norm_num)
  have h := mul_le_mul h1 h2345 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (hn 5)))) (by norm_num)
  norm_num [leafTailSharp] at h ⊢
  exact h

private theorem leaf_cap_sharp_for_weight (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ leafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ leafExceptions, β p) * leafTailSharp := by
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ leafExceptions)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := leaf_tail_sharp_bound (fun p hp => (hTp p (hr p hp)).1)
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


/-- A simple prime supplying 1438207 is at least 149573527. -/
theorem supplier_1438207_lower_of_mem_43783 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : 149573527 ≤ p := by
  by_contra! hsmall
  exact narrow_supplier_cases (t := 104) (ok := fun _ => False) hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h43783 hp hd (by decide) (by decide) (by decide) (by decide) hsmall (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

private def b1438207Sharp : ℚ := (1438208 / 1438207) * (149573528 / 149573526)
private def b524287Far : ℚ := (524288 / 524287) * (16777184 / 16777182)
private def b430783Sharp : ℚ := (430784 / 430783) * (44801432 / 44801430)
private def b127Via430783 : ℚ := (128 / 127) * b430783Sharp

private def weightWithout1048573 (p : ℕ) : ℚ :=
  if p = 1438207 then b1438207Sharp else if p = 524287 then b524287Far else
    if p = 430783 then b430783Sharp else if p = 127 then b127Via430783 else weightWithout430783 p

private theorem weight_without_1048573_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightWithout1048573 p ∧ weightWithout1048573 p ≤ ratio p := by
  by_cases h1438207 : p = 1438207
  · subst p; norm_num [weightWithout1048573, ratio, b1438207Sharp]
  by_cases h524287 : p = 524287
  · subst p; norm_num [weightWithout1048573, ratio, b524287Far]
  by_cases h430783 : p = 430783
  · subst p; norm_num [weightWithout1048573, ratio, b430783Sharp]
  by_cases h127 : p = 127
  · subst p; norm_num [weightWithout1048573, ratio, b127Via430783, b430783Sharp]
  simpa only [weightWithout1048573, if_neg h1438207, if_neg h524287, if_neg h430783, if_neg h127] using
    weight_without_430783_bounds hp h31 h8191

private def mersenneCapWithout1048573 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout1048573 p) * (536870912 / 536870911)

private def leafCapWithout1048573 : ℚ := (∏ p ∈ leafExceptions, weightWithout1048573 p) * leafTailSharp

private theorem mersenne_exception_weights_without_1048573 : ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout1048573 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_without_1048573 : ∀ p ∈ leafExceptions, 1 ≤ weightWithout1048573 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight,
      b211Fixed, b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, ratio]

/-- The 43783 branch requires the simple prime 1048573 when e ≥ 32. -/
theorem mem_1048573_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he32 : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 1048573 ∈ P := by
  classical
  by_contra hn1048573
  have he : 4 ≤ e := by omega
  have h430783P := mem_430783_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have h131071P := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have hm26 := exponent_ge_26 hP E h3391P h43783P h131071P
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h433981P := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout1048573 p ∧
      weightWithout1048573 p ≤ ratio p :=
    fun p hp => weight_without_1048573_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout1048573 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout1048573 p ≤ weightWithout1048573 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [weightWithout1048573, b127Via430783, b430783Sharp]
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 44801431) (by decide)
        (supplier_430783_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1048573, b430783Sharp])
    by_cases h524287 : c = 524287
    · subst c
      rcases supplier_524287_sharp_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar
      · exact (hn1048573 (heq ▸ hp)).elim
      · exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
          (by norm_num [weightWithout1048573, b524287Far])
    have h1048573 : c ≠ 1048573 := fun heq => hn1048573 (heq ▸ hc)
    by_cases h1438207 : c = 1438207
    · subst c
      exact far_step (c := 1438207) (N := 149573527) (by decide)
        (supplier_1438207_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1048573, b1438207Sharp])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b6781Sharp, b216991Sharp, b433981]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (by norm_num) (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b216991Sharp, b433981]
    by_cases h433981 : c = 433981
    · subst c
      exact far_step (c := 433981) (N := 3471847) (by decide)
        (supplier_433981_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b433981])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout1048573, weightWithout430783, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h1048573, h430783, h1438207, h216991, h433981])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout1048573 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout1048573 x ∧
      weightWithout1048573 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout1048573 x ≤ mersenneCapWithout1048573 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_1048573
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout1048573 x ≤ leafCapWithout1048573 := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_1048573
  have hC0 : 0 ≤ mersenneCapWithout1048573 := by
    norm_num [mersenneCapWithout1048573, mersenneExceptions, Finset.prod_insert, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCapWithout1048573 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout1048573 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_1048573 x hx)
    exact mul_nonneg hD (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, weightWithout1048573 x ≤ mersenneCapWithout1048573 * leafCapWithout1048573 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (mersenneCapWithout1048573 * leafCapWithout1048573) < 2 := by
    norm_num [mersenneCapWithout1048573, mersenneExceptions, leafCapWithout1048573, leafExceptions, leafTailSharp,
      Finset.prod_insert, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567]
  exact table_close hm26 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he32)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 1048573. -/
theorem large_h2_divisor_1048573_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 1048573 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 1048573 (mem_1048573_of_mem_43783 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h43783)


private def weightWithout1438207 (p : ℕ) : ℚ :=
  if p = 1438207 then 1 else if p = 524287 then b524287 else weightWithout1048573 p

private theorem weight_without_1438207_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (h1438207 : p ≠ 1438207) :
    1 + 1 / (p : ℚ) ≤ weightWithout1438207 p ∧ weightWithout1438207 p ≤ ratio p := by
  by_cases h524287 : p = 524287
  · subst p
    norm_num [weightWithout1438207, ratio, b524287, b1048573]
  simpa only [weightWithout1438207, if_neg h1438207, if_neg h524287] using
    weight_without_1048573_bounds hp h31 h8191

private def mersenneCapWithout1438207 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout1438207 p) * (536870912 / 536870911)

private def leafCapWithout1438207 : ℚ := (∏ p ∈ leafExceptions, weightWithout1438207 p) * leafTailSharp

private theorem mersenne_exception_weights_without_1438207 : ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout1438207 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_without_1438207 : ∀ p ∈ leafExceptions, 1 ≤ weightWithout1438207 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight,
      b211Fixed, b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, ratio]

/-- The 43783 branch requires the simple prime 1438207 when e ≥ 32. -/
theorem mem_1438207_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he32 : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 1438207 ∈ P := by
  classical
  by_contra hn1438207
  have h1048573P := mem_1048573_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have he : 4 ≤ e := by omega
  have h430783P := mem_430783_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have h131071P := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have hm26 := exponent_ge_26 hP E h3391P h43783P h131071P
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h433981P := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout1438207 p ∧
      weightWithout1438207 p ≤ ratio p :=
    fun p hp => weight_without_1438207_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
      (fun heq => hn1438207 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout1438207 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout1438207 p ≤ weightWithout1438207 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [weightWithout1438207, weightWithout1048573, b127Via430783, b430783Sharp]
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 44801431) (by decide)
        (supplier_430783_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1438207, weightWithout1048573, b430783Sharp])
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (by norm_num) (by decide) (by decide) p hp 1048573 h1048573P hd (by decide)]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b524287, b1048573]
    by_cases h1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 20971459) (by decide)
        (supplier_1048573_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1048573])
    have h1438207 : c ≠ 1438207 := fun heq => hn1438207 (heq ▸ hc)
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b6781Sharp, b216991Sharp, b433981]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (by norm_num) (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b216991Sharp, b433981]
    by_cases h433981 : c = 433981
    · subst c
      exact far_step (c := 433981) (N := 3471847) (by decide)
        (supplier_433981_lower_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b433981])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout1438207, weightWithout1048573, weightWithout430783, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h1048573, h430783, h1438207, h216991, h433981])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout1438207 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout1438207 x ∧
      weightWithout1438207 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout1438207 x ≤ mersenneCapWithout1438207 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_1438207
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout1438207 x ≤ leafCapWithout1438207 := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_1438207
  have hC0 : 0 ≤ mersenneCapWithout1438207 := by
    norm_num [mersenneCapWithout1438207, mersenneExceptions, Finset.prod_insert, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCapWithout1438207 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout1438207 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_1438207 x hx)
    exact mul_nonneg hD (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, weightWithout1438207 x ≤ mersenneCapWithout1438207 * leafCapWithout1438207 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (mersenneCapWithout1438207 * leafCapWithout1438207) < 2 := by
    norm_num [mersenneCapWithout1438207, mersenneExceptions, leafCapWithout1438207, leafExceptions, leafTailSharp,
      Finset.prod_insert, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567]
  exact table_close hm26 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he32)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 1438207. -/
theorem large_h2_divisor_1438207_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 1438207 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 1438207 (mem_1438207_of_mem_43783 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h43783)


/-- The forced simple primes after adjoining 1438207. -/
def coreWith1438207 : Finset ℕ :=
  {3, 5, 7, 13, 127, 211, 421, 3391, 6781, 13567, 43783, 131071, 216991, 433981,
    430783, 524287, 1048573, 1438207}

/-- The enlarged core occurs in this branch. -/
theorem core_with_1438207_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he32 : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h43783 : 43783 ∈ P) : coreWith1438207 ⊆ P := by
  have hz : Nat.Prime 53 := by norm_num
  have he : 4 ≤ e := by omega
  obtain ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have h13 := F1 13 (by norm_num) (by decide) (by decide) 43783 h43783 (by decide)
  have h7 := F1 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h211 := F1 211 (by norm_num) (by decide) (by decide) 421 h421 (by decide)
  have h13567 := mem_13567_of_mem_6781 hP hzP E hm4 hm he h127 h421 h3391 h6781
  have h131071 := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have h216991 := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have h433981 := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have h524287 := mem_524287_of_mem_43783 hP hzP E hm4 hm he h127 h421 h3391 h6781 h43783
  have h430783 := mem_430783_of_mem_43783 hP hzP E hm4 hm he32 h127 h421 h3391 h6781 h43783
  have h1048573 := mem_1048573_of_mem_43783 hP hzP E hm4 hm he32 h127 h421 h3391 h6781 h43783
  have h1438207 := mem_1438207_of_mem_43783 hP hzP E hm4 hm he32 h127 h421 h3391 h6781 h43783
  intro p hp
  simp only [coreWith1438207, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Every simple prime outside the enlarged core is at least 902769. -/
theorem additional_prime_bound_with_1438207 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hS : coreWith1438207 ⊆ P) : ∀ p ∈ P, p ∉ coreWith1438207 → 902769 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (902768 : ℚ)) *
      ∏ p ∈ coreWith1438207, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith1438207, Finset.prod_insert, Finset.prod_singleton]
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hS hcut p hp hn)

private theorem small_supplier_powers_with_1438207 {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P) (hpgt : 1438207 < p)
    (hk : p + 1 = q * k) (hlim : k < 27134) (hqodd : q % 2 = 1) :
    ∃ i j, i ≤ 14 ∧ j ≤ 2 ∧ k = 2 ^ i * 53 ^ j := by
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hq2 : ¬ 2 ∣ q := by clear * - hqodd; omega
  have hkEven := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left hq2
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left q
    have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp hcd
    have h2c := (hc.odd_of_ne_two hc2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hck
    have hchi := Nat.le_of_dvd hkpos h2c
    have hcCore : c ∈ coreWith1438207 := by
      by_contra hnc
      have hcut := additional_prime_bound_with_1438207 hP E hS c hcP hnc
      clear * - hcut hchi hlim
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 127 ∨ c = 211 ∨ c = 421 ∨
        c = 3391 ∨ c = 6781 := by
      simp only [coreWith1438207, Finset.mem_insert, Finset.mem_singleton] at hcCore
      clear * - hcCore hchi hlim
      omega
    have known_supplier {s : ℕ} (hs : s ∈ coreWith1438207) (hsd : c ∣ s + 1)
        (hsSmall : s ≤ 1438207) : False := by
      have hEq := F3 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp s (hS hs) hcd hsd
      omega
    rcases hcEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hEq := h3src p hp hcd
      omega
    · exact h5no p hp hcd
    · exact known_supplier (s := 13) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 43783) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 430783) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 421) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 43783) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 6781) (by decide) (by decide) (by decide)
    · exact known_supplier (s := 216991) (by decide) (by decide) (by decide)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 14 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 27134 ≤ 2 ^ 15).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 27134 ≤ 53 ^ 3).trans (hform ▸ hbig))
  exact ⟨i, j, hi, hj, hform⟩

private theorem narrow_supplier_with_1438207 {m e p q t : ℕ} {P : Finset ℕ} {ok : ℕ → Prop}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P) (hpgt : 1438207 < p)
    (hd : q ∣ p + 1) (hqodd : q % 2 = 1) (ht : t ≤ 27134) (hsmall : p < q * t - 1)
    (hcheck : ∀ i j, i ≤ 14 → j ≤ 2 → 2 ^ i * 53 ^ j < t →
      (q * (2 ^ i * 53 ^ j) - 1).Prime → ok (q * (2 ^ i * 53 ^ j) - 1)) : ok p := by
  obtain ⟨k, hk⟩ := hd
  have hklt : k < t := by
    have hmul : q * k < q * t := by rw [← hk]; omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  obtain ⟨i, j, hi, hj, hform⟩ := small_supplier_powers_with_1438207 hP E hm4
    hS hp hpgt hk (lt_of_lt_of_le hklt ht) hqodd
  have hpEq : p = q * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact hpEq.symm ▸ hcheck i j hi hj (hform ▸ hklt) (hpEq ▸ (hP p hp).1)

/-- A refined bound for a simple supplier of 433981 in the enlarged core. -/
theorem supplier_433981_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hpgt : 1438207 < p) (hd : 433981 ∣ p + 1) : p = 3471847 ∨ 222198271 ≤ p := by
  by_cases hlarge : 222198271 ≤ p
  · exact Or.inr hlarge
  left
  exact narrow_supplier_with_1438207 (t := 512) (ok := fun x => x = 3471847) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) (Nat.lt_of_not_ge hlarge) (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr
      all_goals decide)

/-- A refined bound for a simple supplier of 1048573 in the enlarged core. -/
theorem supplier_1048573_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hpgt : 1438207 < p) (hd : 1048573 ∣ p + 1) : 2147477503 ≤ p := by
  by_contra! hlarge
  exact narrow_supplier_with_1438207 (t := 2048) (ok := fun _ => False) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) hlarge (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

/-- A refined bound for a simple supplier of 1438207 in the enlarged core. -/
theorem supplier_1438207_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hpgt : 1438207 < p) (hd : 1438207 ∣ p + 1) : 304899883 ≤ p := by
  by_contra! hlarge
  exact narrow_supplier_with_1438207 (t := 212) (ok := fun _ => False) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) hlarge (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

/-- A refined bound for a simple supplier of 430783 in the enlarged core. -/
theorem supplier_430783_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hpgt : 1438207 < p) (hd : 430783 ∣ p + 1) : 11688865921 ≤ p := by
  by_contra! hlarge
  exact narrow_supplier_with_1438207 (t := 27134) (ok := fun _ => False) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) hlarge (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

/-- A refined bound for a simple supplier of 131071 in the enlarged core. -/
theorem supplier_131071_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hpgt : 1438207 < p) (hd : 131071 ∣ p + 1) : p = 4194271 ∨ 67108351 ≤ p := by
  by_cases hlarge : 67108351 ≤ p
  · exact Or.inr hlarge
  left
  exact narrow_supplier_with_1438207 (t := 512) (ok := fun x => x = 4194271) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) (Nat.lt_of_not_ge hlarge) (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr
      all_goals decide)

/-- A refined bound for a simple supplier of 43783 in the enlarged core. -/
theorem supplier_43783_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hpgt : 1438207 < p) (hd : 43783 ∣ p + 1) : p = 5604223 ∨ 245972893 ≤ p := by
  by_cases hlarge : 245972893 ≤ p
  · exact Or.inr hlarge
  left
  exact narrow_supplier_with_1438207 (t := 5618) (ok := fun x => x = 5604223) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) (Nat.lt_of_not_ge hlarge) (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr
      all_goals decide)


private def b433981Extra : ℚ := (433982 / 433981) * (222198272 / 222198270)
private def b216991Extra : ℚ := (216992 / 216991) * b433981Extra
private def b6781Extra : ℚ := (6782 / 6781) * b216991Extra
private def b3391Extra : ℚ := (3392 / 3391) * b6781Extra
private def b1048573Extra : ℚ := (1048574 / 1048573) * (2147477504 / 2147477502)
private def b524287Extra : ℚ := (524288 / 524287) * b1048573Extra
private def b430783Extra : ℚ := (430784 / 430783) * (11688865922 / 11688865920)
private def b127Extra : ℚ := (128 / 127) * b430783Extra
private def b1438207Extra : ℚ := (1438208 / 1438207) * (304899884 / 304899882)

private def weightWithout3471847 (p : ℕ) : ℚ :=
  if p = 433981 then b433981Extra else
  if p = 216991 then b216991Extra else
  if p = 6781 then b6781Extra else
  if p = 3391 then b3391Extra else
  if p = 1048573 then b1048573Extra else
  if p = 524287 then b524287Extra else
  if p = 430783 then b430783Extra else
  if p = 127 then b127Extra else
  if p = 1438207 then b1438207Extra else
  weightWithout1438207 p

private theorem weight_without_3471847_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightWithout3471847 p ∧ weightWithout3471847 p ≤ ratio p := by
  by_cases hp433981 : p = 433981
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp216991 : p = 216991
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp6781 : p = 6781
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp3391 : p = 3391
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp1048573 : p = 1048573
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp524287 : p = 524287
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp430783 : p = 430783
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp127 : p = 127
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  by_cases hp1438207 : p = 1438207
  · subst p
    norm_num [weightWithout3471847, ratio, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra]
  simpa only [weightWithout3471847, if_neg hp433981, if_neg hp216991, if_neg hp6781, if_neg hp3391, if_neg hp1048573, if_neg hp524287, if_neg hp430783, if_neg hp127, if_neg hp1438207] using
    weight_without_1438207_bounds hp h31 h8191 hp1438207

private def mersenneCapWithout3471847 : ℚ :=
  (∏ p ∈ mersenneExceptions, weightWithout3471847 p) * (536870912 / 536870911)

private def leafCapWithout3471847 : ℚ := (∏ p ∈ leafExceptions, weightWithout3471847 p) * leafTailSharp

private theorem mersenne_exception_weights_without_3471847 : ∀ p ∈ mersenneExceptions, 1 ≤ weightWithout3471847 p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_without_3471847 : ∀ p ∈ leafExceptions, 1 ≤ weightWithout3471847 p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight,
      b211Fixed, b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, ratio]

/-- The 43783 branch requires the simple prime 3471847 when e ≥ 32. -/
theorem mem_3471847_of_mem_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he32 : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : 3471847 ∈ P := by
  classical
  by_contra hn3471847
  have hS := core_with_1438207_subset hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have h1048573P := mem_1048573_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have he : 4 ≤ e := by omega
  have h430783P := mem_430783_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have h131071P := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have hm26 := exponent_ge_26 hP E h3391P h43783P h131071P
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h433981P := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightWithout3471847 p ∧
      weightWithout3471847 p ≤ ratio p :=
    fun p hp => weight_without_3471847_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightWithout3471847 c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightWithout3471847 p ≤ weightWithout3471847 c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      exact far_step (c := 43783) (N := 5604223) (by decide)
        (supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd) hwp
        (by norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b43783])
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, b127Via430783, b430783Sharp]
    by_cases h430783 : c = 430783
    · subst c
      have hlo := supplier_430783_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      exact far_step (c := 430783) (N := 11688865921) (by decide)
        (supplier_430783_with_1438207 hP E hm4 hS hp (by omega) hd) hwp
        (by norm_num [weightWithout3471847, b430783Extra])
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (by norm_num) (by decide) (by decide) p hp 1048573 h1048573P hd (by decide)]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b524287, b1048573]
    by_cases h1048573 : c = 1048573
    · subst c
      have hlo := supplier_1048573_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      exact far_step (c := 1048573) (N := 2147477503) (by decide)
        (supplier_1048573_with_1438207 hP E hm4 hS hp (by omega) hd) hwp
        (by norm_num [weightWithout3471847, b1048573Extra])
    by_cases h1438207 : c = 1438207
    · subst c
      have hlo := supplier_1438207_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      exact far_step (c := 1438207) (N := 304899883) (by decide)
        (supplier_1438207_with_1438207 hP E hm4 hS hp (by omega) hd) hwp
        (by norm_num [weightWithout3471847, b1438207Extra])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b6781Sharp, b216991Sharp, b433981]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (by norm_num) (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b216991Sharp, b433981]
    by_cases h433981 : c = 433981
    · subst c
      have hlo := supplier_433981_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      rcases supplier_433981_with_1438207 hP E hm4 hS hp (by omega) hd with heq | hfar
      · exact (hn3471847 (heq ▸ hp)).elim
      · exact far_step (c := 433981) (N := 222198271) (by decide) hfar hwp
          (by norm_num [weightWithout3471847, b433981Extra])
    by_cases h131071 : c = 131071
    · subst c
      have hfar : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      exact far_step (c := 131071) (N := 4194271) (by decide) hfar hwp
        (by norm_num [weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b131071Next])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightWithout3471847, weightWithout1438207, weightWithout1048573, weightWithout430783, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h1048573, h430783, h1438207, h216991, h433981])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightWithout3471847 hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightWithout3471847 x ∧
      weightWithout3471847 x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightWithout3471847 x ≤ mersenneCapWithout3471847 := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_without_3471847
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightWithout3471847 x ≤ leafCapWithout3471847 := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_without_3471847
  have hC0 : 0 ≤ mersenneCapWithout3471847 := by
    norm_num [mersenneCapWithout3471847, mersenneExceptions, Finset.prod_insert, weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCapWithout3471847 := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightWithout3471847 x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_without_3471847 x hx)
    exact mul_nonneg hD (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, weightWithout3471847 x ≤ mersenneCapWithout3471847 * leafCapWithout3471847 := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (mersenneCapWithout3471847 * leafCapWithout3471847) < 2 := by
    norm_num [mersenneCapWithout3471847, mersenneExceptions, leafCapWithout3471847, leafExceptions, leafTailSharp,
      Finset.prod_insert, weightWithout3471847, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567]
  exact table_close hm26 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he32)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution in the 43783 branch is divisible by 3471847. -/
theorem large_h2_divisor_3471847_of_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd43783 : 43783 ∣ n) : 3471847 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact dvd_of_mem 3471847 (mem_3471847_of_mem_43783 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h43783)


/-- A refined lower bound for a simple supplier of 3471847. -/
theorem supplier_3471847_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hd : 3471847 ∣ p + 1) : 111099103 ≤ p := by
  have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  have hpgt : 1438207 < p := by omega
  by_contra! hlarge
  exact narrow_supplier_with_1438207 (t := 32) (ok := fun _ => False) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) hlarge (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

/-- A refined lower bound for a simple supplier of 4194271. -/
theorem supplier_4194271_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hd : 4194271 ∣ p + 1) : 33554167 ≤ p := by
  have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  have hpgt : 1438207 < p := by omega
  by_contra! hlarge
  exact narrow_supplier_with_1438207 (t := 8) (ok := fun _ => False) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) hlarge (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

/-- A refined lower bound for a simple supplier of 5604223. -/
theorem supplier_5604223_with_1438207 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ x ∈ P, (x + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ x ∈ P, x)
    (hm4 : m % 4 = 2) (hS : coreWith1438207 ⊆ P) (hp : p ∈ P)
    (hd : 5604223 ∣ p + 1) : 44833783 ≤ p := by
  have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  have hpgt : 1438207 < p := by omega
  by_contra! hlarge
  exact narrow_supplier_with_1438207 (t := 8) (ok := fun _ => False) hP E hm4 hS hp hpgt hd
    (by decide) (by decide) hlarge (by
      intro i j hi hj hlim hPr
      interval_cases i <;> interval_cases j
      all_goals norm_num at hlim
      all_goals norm_num at hPr)

private def b3471847Closed : ℚ := (3471848 / 3471847) * (111099104 / 111099102)
private def b433981Closed : ℚ := (433982 / 433981) * b3471847Closed
private def b216991Closed : ℚ := (216992 / 216991) * b433981Closed
private def b6781Closed : ℚ := (6782 / 6781) * b216991Closed
private def b3391Closed : ℚ := (3392 / 3391) * b6781Closed
private def b4194271Closed : ℚ := (4194272 / 4194271) * (33554168 / 33554166)
private def b131071Closed : ℚ := (131072 / 131071) * b4194271Closed
private def b5604223Closed : ℚ := (5604224 / 5604223) * (44833784 / 44833782)
private def b43783Closed : ℚ := (43784 / 43783) * b5604223Closed
private def b13Closed : ℚ := (14 / 13) * b43783Closed
private def b7Closed : ℚ := (8 / 7) * b13Closed

private def weightNearSuppliers (p : ℕ) : ℚ :=
  if p = 3471847 then b3471847Closed else
  if p = 433981 then b433981Closed else
  if p = 216991 then b216991Closed else
  if p = 6781 then b6781Closed else
  if p = 3391 then b3391Closed else
  if p = 4194271 then b4194271Closed else
  if p = 131071 then b131071Closed else
  if p = 5604223 then b5604223Closed else
  if p = 43783 then b43783Closed else
  if p = 13 then b13Closed else
  if p = 7 then b7Closed else
  weightWithout3471847 p

private theorem weight_near_suppliers_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightNearSuppliers p ∧ weightNearSuppliers p ≤ ratio p := by
  by_cases hp3471847 : p = 3471847
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp433981 : p = 433981
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp216991 : p = 216991
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp6781 : p = 6781
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp3391 : p = 3391
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp4194271 : p = 4194271
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp131071 : p = 131071
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp5604223 : p = 5604223
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp43783 : p = 43783
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp13 : p = 13
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  by_cases hp7 : p = 7
  · subst p
    norm_num [weightNearSuppliers, ratio, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed]
  simpa only [weightNearSuppliers, if_neg hp3471847, if_neg hp433981, if_neg hp216991, if_neg hp6781, if_neg hp3391, if_neg hp4194271, if_neg hp131071, if_neg hp5604223, if_neg hp43783, if_neg hp13, if_neg hp7] using
    weight_without_3471847_bounds hp h31 h8191

private def mersenneCapNearSuppliers : ℚ :=
  (∏ p ∈ mersenneExceptions, weightNearSuppliers p) * (536870912 / 536870911)

private def leafCapNearSuppliers : ℚ := (∏ p ∈ leafExceptions, weightNearSuppliers p) * leafTailSharp

private theorem mersenne_exception_weights_near_suppliers : ∀ p ∈ mersenneExceptions, 1 ≤ weightNearSuppliers p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird,
      weight, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, ratio]

private theorem leaf_exception_weights_near_suppliers : ∀ p ∈ leafExceptions, 1 ≤ weightNearSuppliers p := by
  intro p hp
  simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight,
      b211Fixed, b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, ratio]

/-- The exact product balance excludes the branch containing 43783. -/
theorem impossible_balance_with_43783 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he32 : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h43783P : 43783 ∈ P) : False := by
  classical
  have h3471847P := mem_3471847_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have hS := core_with_1438207_subset hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have h1048573P := mem_1048573_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have he : 4 ≤ e := by omega
  have h430783P := mem_430783_of_mem_43783 hP hzP E hm4 hm he32 h127P h421P h3391P h6781P h43783P
  have h131071P := mem_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have hm26 := exponent_ge_26 hP E h3391P h43783P h131071P
  have h216991P := mem_216991_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have h433981P := mem_433981_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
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
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weightNearSuppliers p ∧
      weightNearSuppliers p ≤ ratio p :=
    fun p hp => weight_near_suppliers_bounds (hP p hp).1.two_le (fun heq => hn31 (heq ▸ hp)) (fun heq => hn8191 (heq ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weightNearSuppliers c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * weightNearSuppliers p ≤ weightNearSuppliers c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      have heq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
      rw [heq]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b7With43783, b13With43783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, b13With43783, b43783]
    by_cases h43783 : c = 43783
    · subst c
      have hlo := supplier_43783_lower hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd
      rcases supplier_43783_with_1438207 hP E hm4 hS hp (by omega) hd with heq | hfar
      · rw [heq]
        norm_num [weightNearSuppliers, b43783Closed, b5604223Closed]
      · exact far_step (c := 43783) (N := 245972893) (by decide) hfar hwp
          (by norm_num [weightNearSuppliers, b43783Closed, b5604223Closed])
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, b127Via430783, b430783Sharp]
    by_cases h430783 : c = 430783
    · subst c
      have hlo := supplier_430783_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      exact far_step (c := 430783) (N := 11688865921) (by decide)
        (supplier_430783_with_1438207 hP E hm4 hS hp (by omega) hd) hwp
        (by norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b430783Extra])
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (by norm_num) (by decide) (by decide) p hp 1048573 h1048573P hd (by decide)]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b524287, b1048573]
    by_cases h1048573 : c = 1048573
    · subst c
      have hlo := supplier_1048573_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      exact far_step (c := 1048573) (N := 2147477503) (by decide)
        (supplier_1048573_with_1438207 hP E hm4 hS hp (by omega) hd) hwp
        (by norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b1048573Extra])
    by_cases h1438207 : c = 1438207
    · subst c
      have hlo := supplier_1438207_lower_of_mem_43783 hP hzP E hm4 hm he
        h127P h421P h3391P h6781P h43783P hp hd
      exact far_step (c := 1438207) (N := 304899883) (by decide)
        (supplier_1438207_with_1438207 hP E hm4 hS hp (by omega) hd) hwp
        (by norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b1438207Extra])
    by_cases h211 : c = 211
    · subst c
      have heq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)
      rw [heq]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b211Fixed, b421Fixed]
    by_cases h421 : c = 421
    · subst c
      have heq := F3 421 (by norm_num) (by decide) (by decide) p hp 43783 h43783P hd (by decide)
      have hd13 : 13 ∣ p + 1 := heq.symm ▸ (by decide : 13 ∣ 43783 + 1)
      exact ((by decide : ¬ (421 : ℕ) ≤ 13) (hmin 13 (by norm_num) (by decide) (by decide) hd13)).elim
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, b13567])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b6781Sharp, b216991Sharp, b433981]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (by norm_num) (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, b216991Sharp, b433981]
    by_cases h433981 : c = 433981
    · subst c
      rw [F3 433981 (by norm_num) (by decide) (by decide) p hp 3471847 h3471847P hd (by decide)]
      norm_num [weightNearSuppliers, b433981Closed, b3471847Closed]
    by_cases h131071 : c = 131071
    · subst c
      have hlo : 4194271 ≤ p := by
        rcases supplier_131071_of_mem_43783 hP hzP E hm4 hm he h127P h421P h3391P h6781P h43783P hp hd with heq | hfar <;> omega
      rcases supplier_131071_with_1438207 hP E hm4 hS hp (by omega) hd with heq | hfar
      · rw [heq]
        norm_num [weightNearSuppliers, b131071Closed, b4194271Closed]
      · exact far_step (c := 131071) (N := 67108351) (by decide) hfar hwp
          (by norm_num [weightNearSuppliers, b131071Closed, b4194271Closed])
    by_cases h3471847 : c = 3471847
    · subst c
      exact far_step (c := 3471847) (N := 111099103) (by decide)
        (supplier_3471847_with_1438207 hP E hm4 hS hp hd) hwp
        (by norm_num [weightNearSuppliers, b3471847Closed])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide)
        (supplier_4194271_with_1438207 hP E hm4 hS hp hd) hwp
        (by norm_num [weightNearSuppliers, b4194271Closed])
    by_cases h5604223 : c = 5604223
    · subst c
      exact far_step (c := 5604223) (N := 44833783) (by decide)
        (supplier_5604223_with_1438207 hP E hm4 hS hp hd) hwp
        (by norm_num [weightNearSuppliers, b5604223Closed])
    have h31 : c ≠ 31 := fun heq => hn31 (heq ▸ hc)
    have h8191 : c ≠ 8191 := fun heq => hn8191 (heq ▸ hc)
    exact (hne (by simp [weightNearSuppliers, weightWithout3471847, weightWithout1438207, weightWithout1048573, weightWithout430783, weightWithout524287, weight216991, weight131071, weight43783, weightThird, weight, ratio, hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h43783, h131071, h524287, h1048573, h430783, h1438207, h216991, h433981, h3471847, h4194271, h5604223])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E weightNearSuppliers hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ weightNearSuppliers x ∧
      weightNearSuppliers x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    refine ⟨?_, h2⟩
    have hp : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith

  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), weightNearSuppliers x ≤ mersenneCapNearSuppliers := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_exception_weights_near_suppliers
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), weightNearSuppliers x ≤ leafCapNearSuppliers := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_exception_weights_near_suppliers
  have hC0 : 0 ≤ mersenneCapNearSuppliers := by
    norm_num [mersenneCapNearSuppliers, mersenneExceptions, Finset.prod_insert, weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio, b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next]
  have hD0 : 0 ≤ leafCapNearSuppliers := by
    have hD : 0 ≤ ∏ x ∈ leafExceptions, weightNearSuppliers x :=
      Finset.prod_nonneg fun x hx => zero_le_one.trans (leaf_exception_weights_near_suppliers x hx)
    exact mul_nonneg hD (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, weightNearSuppliers x ≤ mersenneCapNearSuppliers * leafCapNearSuppliers := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 26) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (mersenneCapNearSuppliers * leafCapNearSuppliers) < 2 := by
    norm_num [mersenneCapNearSuppliers, mersenneExceptions, leafCapNearSuppliers, leafExceptions, leafTailSharp,
      Finset.prod_insert, weightNearSuppliers, weightWithout3471847, b3471847Closed, b433981Closed, b216991Closed, b6781Closed, b3391Closed, b4194271Closed, b131071Closed, b5604223Closed, b43783Closed, b13Closed, b7Closed, b433981Extra, b216991Extra, b6781Extra, b3391Extra, b1048573Extra, b524287Extra, b430783Extra, b127Extra, b1438207Extra, weightWithout1438207, weightWithout1048573, weightWithout430783, b1438207Sharp, b524287Far, b127Via430783, b430783Sharp, weightWithout524287, b127VeryFar, b524287, b1048573, weight216991, weight131071, weight43783, weightThird, weight, ratio,
      b7With43783, b13With43783, b43783, b127Sharp, b430783, b131071Next, b211Fixed,
      b421Fixed, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567]
  exact table_close hm26 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he32)
    hC0 hD0 (le_refl _) hnum



/-- A large H2 solution with 3391 and 6781 cannot contain 43783. -/
theorem large_h2_not_dvd_43783 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    : ¬ 43783 ∣ n := by
  intro hd43783
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hm => (Finset.mem_filter.mp hm).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 := by clear * - he he2; omega
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h43783 := mem_of_dvd 43783 (by norm_num) (by decide) (by decide) hd43783
  exact impossible_balance_with_43783 hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 h43783

/-- A large H2 solution with 3391 and 6781 must contain 53887. -/
theorem large_h2_divisor_53887_of_mem_6781 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n) : 53887 ∣ n := by
  rcases large_h2_divisor_43783_or_53887 h hS he h4 ha hd3391 hd6781 with h43783 | h53887
  · exact (large_h2_not_dvd_43783 h hS he h4 ha hd3391 hd6781 h43783.1).elim
  · exact h53887.1


theorem supplier_127_cutoff_of_large_53887_source {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (h3 : 3 ∣ m / 2) (hp : p ∈ P) (hd : 127 ∣ p + 1) :
    p = 430783 ∨ 1500000 ≤ p := by
  by_cases hlarge : 1500000 ≤ p
  · exact Or.inr hlarge
  left
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [Nat.eq_zero_of_le_zero hk0] at hk
  have hlim : k < 12000 := by clear * - hk hlarge; omega
  have hpodd := (hP p hp).1.eq_two_or_odd.resolve_left (hP p hp).2
  have htwo : 2 ∣ p + 1 := by clear * - hpodd; omega
  have hkEven : 2 ∣ k := (Nat.prime_two.dvd_mul.mp (hk ▸ htwo)).resolve_left (by decide)
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hcd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13 := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm (by omega)
  have hFactors : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ k → c = 53 := by
    intro c hc hc2 hck
    by_contra hcz
    have hcd : c ∣ p + 1 := hk.symm ▸ hck.mul_left 127
    have hcP := F1 c hc hc2 (Finset.notMem_singleton.mpr hcz) p hp hcd
    have h2c := (hc.odd_of_ne_two hc2).coprime_two_left.mul_dvd_of_dvd_of_dvd hkEven hck
    have hchi := Nat.le_of_dvd hkpos h2c
    have hcCore : c ∈ core6781 := by
      by_contra hnc
      have hcut := additional_simple_prime_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 c hcP hnc
      clear * - hcut hchi hlim
      omega
    have hcEq : c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 127 ∨ c = 211 ∨ c = 421 ∨ c = 3391 := by
      simp only [core6781, Finset.mem_insert, Finset.mem_singleton] at hcCore
      clear * - hcCore hchi hlim
      omega
    have hd : 127 ∣ p + 1 := ⟨k, hk⟩
    rcases hcEq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ 127 ∣ 5 + 1) ((h3src p hp hcd) ▸ hd)
    · exact h5no p hp hcd
    · have hEq := F3 7 (by decide) (by decide) (by decide) p hp 13 h13 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 13 + 1) (hEq ▸ hd)
    · exact BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E hm4 hp hcd h3
    · exact F6 127 (by norm_num) (by decide) (by decide) p hp (hk.symm ▸ Nat.mul_dvd_mul_left 127 hck)
    · have hEq := F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 421 + 1) (hEq ▸ hd)
    · have hEq := F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 53887 + 1) (hEq ▸ hd)
    · have hEq := F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781 hcd (by decide)
      exact (by decide : ¬ 127 ∣ 6781 + 1) (hEq ▸ hd)
  obtain ⟨i, j, hform⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.ne_of_gt hkpos) hFactors
  have hi : i ≤ 13 := by
    by_contra! hi
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
    exact (Nat.not_le.mpr hlim) ((by decide : 12000 ≤ 2 ^ 14).trans
      (hform ▸ hpow.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hj : j ≤ 2 := by
    by_contra! hj
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (53 : ℕ)) hj
    have hbig := hpow.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ i))
    exact (Nat.not_le.mpr hlim) ((by decide : 12000 ≤ 53 ^ 3).trans (hform ▸ hbig))
  have hpEq : p = 127 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hform] at hlim
  rw [hpEq] at hpPr ⊢
  clear * - hi hj hlim hpPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr
  all_goals decide

private theorem supplier_131071_cutoff_of_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hp : p ∈ P) (hd : 131071 ∣ p + 1) : 4194271 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 32 := by omega
  obtain ⟨i, j, hi, hj, hform⟩ :=
    small_supplier_multiplier hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 (by decide) hp hk (by omega)
  have hpEq : p = 131071 * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  have hpPr := (hP p hp).1
  rw [hpEq] at hpPr
  rw [hform] at hlim
  clear * - hi hj hlim hpPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hlim
  all_goals norm_num at hpPr

private theorem large_source_odd_supplier_bound {m e p q k : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hq : 5 < q) (hp : p ∈ P) (hk : p + 1 = q * k)
    (hlim : k < 64) (check : ∀ i j : ℕ, i ≤ 5 → j ≤ 1 →
      2 ^ i * 53 ^ j < k + 1 → ¬ (q * (2 ^ i * 53 ^ j) - 1).Prime) : False := by
  obtain ⟨i, j, hi, hj, hform⟩ :=
    small_supplier_multiplier hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 hq hp hk hlim
  have hpEq : p = q * (2 ^ i * 53 ^ j) - 1 := by rw [← hform, ← hk, Nat.add_sub_cancel]
  exact check i j hi hj (by omega) (hpEq ▸ (hP p hp).1)

private theorem supplier_430783_bound_of_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hp : p ∈ P) (hd : 430783 ∣ p + 1) : 3446263 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 8 := by omega
  refine large_source_odd_supplier_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 h3
    (by decide) hp hk (by omega) ?_
  intro i j hi hj hpow hPr
  have hprod : 2 ^ i * 53 ^ j < 8 := by omega
  clear * - hi hj hprod hPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hprod
  all_goals norm_num at hPr

private theorem supplier_1438207_bound_of_three {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 4 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hp : p ∈ P) (hd : 1438207 ∣ p + 1) : 92045247 ≤ p := by
  by_contra! hfar
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 64 := by omega
  refine large_source_odd_supplier_bound hP hzP E hm4 hm he h127 h421 h3391 h6781 h3
    (by decide) hp hk hlim ?_
  intro i j hi hj hpow hPr
  have hprod : 2 ^ i * 53 ^ j < 64 := by omega
  clear * - hi hj hprod hPr
  interval_cases i <;> interval_cases j
  all_goals norm_num at hprod
  all_goals norm_num at hPr

private def b53887Far : ℚ := (53888 / 53887) * ratio 3448767
private def b421Far53887 : ℚ := (422 / 421) * b53887Far
private def b211Far53887 : ℚ := (212 / 211) * b421Far53887
private def b131071Far53887 : ℚ := (131072 / 131071) * ratio 4194271
private def b127Far53887 : ℚ := (128 / 127) * ratio 1500000

private def b430783Far53887 : ℚ := (430784 / 430783) * ratio 3446263
private def b127Closed53887 : ℚ := (128 / 127) * b430783Far53887
private def b1438207Closed53887 : ℚ := (1438208 / 1438207) * ratio 92045247

private def weightFar53887 (missing p : ℕ) : ℚ :=
  if p = missing then 1 else if p = 53887 then b53887Far else
  if p = 421 then b421Far53887 else if p = 211 then b211Far53887 else
  if p = 131071 then b131071Far53887 else
  if p = 127 ∧ missing = 430783 then b127Far53887 else
  if p = 127 ∧ missing = 107773 then b127Closed53887 else
  if p = 430783 ∧ missing = 107773 then b430783Far53887 else
  if p = 1438207 ∧ missing = 107773 then b1438207Closed53887 else weightThird p

private theorem weight_far53887_bounds {missing p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (hmiss : p ≠ missing) :
    1 + 1 / (p : ℚ) ≤ weightFar53887 missing p ∧ weightFar53887 missing p ≤ ratio p := by
  by_cases h53887 : p = 53887
  · subst p; norm_num [weightFar53887, hmiss, ratio, b53887Far]
  by_cases h421 : p = 421
  · subst p; norm_num [weightFar53887, hmiss, ratio, b421Far53887, b53887Far]
  by_cases h211 : p = 211
  · subst p; norm_num [weightFar53887, hmiss, ratio, b211Far53887, b421Far53887, b53887Far]
  by_cases h131071 : p = 131071
  · subst p; norm_num [weightFar53887, hmiss, ratio, b131071Far53887]
  by_cases h127 : p = 127 ∧ missing = 430783
  · obtain ⟨rfl, rfl⟩ := h127
    norm_num [weightFar53887, ratio, b127Far53887]
  by_cases h127a : p = 127 ∧ missing = 107773
  · obtain ⟨rfl, rfl⟩ := h127a
    norm_num [weightFar53887, ratio, b127Closed53887, b430783Far53887]
  by_cases h430783 : p = 430783 ∧ missing = 107773
  · obtain ⟨rfl, rfl⟩ := h430783
    norm_num [weightFar53887, ratio, b430783Far53887]
  by_cases h1438207 : p = 1438207 ∧ missing = 107773
  · obtain ⟨rfl, rfl⟩ := h1438207
    norm_num [weightFar53887, ratio, b1438207Closed53887]
  simpa only [weightFar53887, if_neg hmiss, if_neg h53887, if_neg h421, if_neg h211,
    if_neg h131071, if_neg h127, if_neg h127a, if_neg h430783, if_neg h1438207] using weight_third_bounds hp h31 h8191

/-- If the source of 53887 is large and 3 divides the half exponent, the balance
forces 131071, 524287, and 430783. -/
theorem mem_required_of_no_107773_of_three {m e missing : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) (hn107773 : 107773 ∉ P)
    (hchoices : missing = 131071 ∨ missing = 524287 ∨ missing = 430783 ∨ missing = 107773)
    (h430783P : missing = 107773 → 430783 ∈ P) : missing ∈ P := by
  classical
  by_contra hn
  have he3 : 3 ≤ e := by omega
  have he4 : 4 ≤ e := by omega
  have h53887P := mem_53887_of_three_dvd_half hP hzP E hm4 hm he4 h127P h421P h3391P h6781P h3
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightFar53887 missing
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_far53887_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp)) (fun h => hn (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hcm : c ≠ missing := fun h => hn (h ▸ hc)
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      rcases hchoices with rfl | rfl | rfl | rfl <;>
        norm_num [β, weightFar53887, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      rcases hchoices with rfl | rfl | rfl | rfl <;>
        norm_num [β, weightFar53887, weightThird, b7Third, b13Third]
    by_cases h13 : c = 13
    · subst c
      exact (BranchAbundanceLower.three_not_dvd_half_of_supplier_13 hP E hm4 hp hd h3).elim
    by_cases h127 : c = 127
    · subst c
      by_cases hm430783 : missing = 430783
      · have hfar : 1500000 ≤ p := by
          rcases supplier_127_cutoff_of_large_53887_source hP hzP E hm4 hm he4
              h127P h421P h3391P h6781P h53887P h3 hp hd with h | hfar
          · exact (hn (hm430783.symm ▸ h ▸ hp)).elim
          · exact hfar
        exact far_step (c := 127) (N := 1500000) (by decide) hfar hwp
          (by norm_num [β, weightFar53887, hm430783, b127Far53887, ratio])
      · by_cases hm107773 : missing = 107773
        · rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 (h430783P hm107773) hd (by decide)]
          norm_num [β, weightFar53887, hm107773, b127Closed53887, b430783Far53887, ratio]
        have hfar : 430783 ≤ p := by
          rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
          · exact (hn3301 hp).elim
          · exact hfar
        exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [β, weightFar53887, hcm, hm430783, hm107773, weightThird, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      rcases hchoices with rfl | rfl | rfl | rfl <;>
        norm_num [β, weightFar53887, b211Far53887, b421Far53887, b53887Far, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      rcases hchoices with rfl | rfl | rfl | rfl <;>
        norm_num [β, weightFar53887, b421Far53887, b53887Far, ratio]
    by_cases h53887 : c = 53887
    · subst c
      have hfar : 3448767 ≤ p := by
        rcases (supplier_53887_and_107773_cutoffs hP hzP E hm4 hm he4
          h127P h421P h3391P h6781P h3 hp).1 hd with rfl | hfar
        · exact (hn107773 hp).elim
        · exact hfar
      exact far_step (c := 53887) (N := 3448767) (by decide) hfar hwp
        (by norm_num [β, weightFar53887, hcm, b53887Far, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightFar53887, hcm, weightThird, b13567, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      rcases hchoices with rfl | rfl | rfl | rfl <;>
        norm_num [β, weightFar53887, weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [β, weightFar53887, hcm, weightThird, weight, b6781, ratio])
    by_cases h131071 : c = 131071
    · subst c
      exact far_step (c := 131071) (N := 4194271) (by decide)
        (supplier_131071_cutoff_of_three hP hzP E hm4 hm he4 h127P h421P h3391P h6781P h3 hp hd)
        hwp (by norm_num [β, weightFar53887, hcm, b131071Far53887, ratio])
    by_cases h430783 : c = 430783 ∧ missing = 107773
    · obtain ⟨rfl, rfl⟩ := h430783
      exact far_step (c := 430783) (N := 3446263) (by decide)
        (supplier_430783_bound_of_three hP hzP E hm4 hm he4 h127P h421P h3391P h6781P h3 hp hd)
        hwp (by norm_num [β, weightFar53887, b430783Far53887, ratio])
    by_cases h1438207 : c = 1438207 ∧ missing = 107773
    · obtain ⟨rfl, rfl⟩ := h1438207
      exact far_step (c := 1438207) (N := 92045247) (by decide)
        (supplier_1438207_bound_of_three hP hzP E hm4 hm he4 h127P h421P h3391P h6781P h3 hp hd)
        hwp (by norm_num [β, weightFar53887, b1438207Closed53887, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightFar53887, weightThird, weight, ratio, hcm,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h131071, h430783, h1438207])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hchoices with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightFar53887, weightThird, weight, ratio, b7Third, b13Third, b127,
        b127Far53887, b131071Far53887, b127Closed53887, b430783Far53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hchoices with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightFar53887, weightThird, weight, ratio, b211Far53887, b421Far53887,
        b53887Far, b3391, b6781, b13567, b1438207Closed53887, b127Closed53887, b430783Far53887]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), β x ≤ C := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hMC
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), β x ≤ D := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hLD
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hMC p hp)) (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hLD p hp)) (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, β x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    rcases hchoices with rfl | rfl | rfl | rfl <;>
      norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
        weightFar53887, weightThird, weight, ratio, b7Third, b13Third, b127, b127Far53887,
        b131071Far53887, b211Far53887, b421Far53887, b53887Far, b3391, b6781, b13567, b1438207Closed53887, b127Closed53887, b430783Far53887]
  exact table_close hm (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum


/-- If 3 divides the half exponent in this branch, 107773 must supply 53887. -/
theorem mem_107773_of_three_dvd_half {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h3 : 3 ∣ m / 2) : 107773 ∈ P := by
  by_contra hNo
  have h430 : 430783 ∈ P :=
    mem_required_of_no_107773_of_three hP hzP E hm4 hm he h127 h421 h3391 h6781 h3 hNo
      (by decide) (fun hf => by omega)
  exact hNo (mem_required_of_no_107773_of_three hP hzP E hm4 hm he h127 h421 h3391
    h6781 h3 hNo (by decide) (fun _ => h430))


/-- A large solution in the 3391 and 6781 branch requires 107773 if 3 divides its half exponent. -/
theorem large_h2_divisor_107773_of_three_dvd_half {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hd3 : 3 ∣ padicValNat 2 n / 2) :
    107773 ∣ n := by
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
  have he32 : 32 ≤ n.factorization 53 := by omega
  have ha22 : 22 ≤ padicValNat 2 n := by omega
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  exact dvd_of_mem 107773
    (mem_107773_of_three_dvd_half hP hzP E h4 ha22 he32 h127 h421 h3391 h6781 hd3)


private def b13Without131071 : ℚ := (14 / 13) * b176383
private def b7Without131071 : ℚ := (8 / 7) * b13Without131071
private def b53887Remote : ℚ := (53888 / 53887) * ratio 55180287
private def b421Remote53887 : ℚ := (422 / 421) * b53887Remote
private def b211Remote53887 : ℚ := (212 / 211) * b421Remote53887

private def weightWithout131071 (p : ℕ) : ℚ :=
  if p = 131071 then 1 else if p = 7 then b7Without131071 else
  if p = 13 then b13Without131071 else if p = 176383 then b176383 else
  if p = 53887 then b53887Remote else if p = 421 then b421Remote53887 else
  if p = 211 then b211Remote53887 else weightThird p

private theorem weight_without_131071_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (hn : p ≠ 131071) :
    1 + 1 / (p : ℚ) ≤ weightWithout131071 p ∧ weightWithout131071 p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p; norm_num [weightWithout131071, ratio, b7Without131071, b13Without131071, b176383]
  by_cases h13 : p = 13
  · subst p; norm_num [weightWithout131071, ratio, b13Without131071, b176383]
  by_cases h176383 : p = 176383
  · subst p; norm_num [weightWithout131071, ratio, b176383]
  by_cases h53887 : p = 53887
  · subst p; norm_num [weightWithout131071, ratio, b53887Remote]
  by_cases h421 : p = 421
  · subst p; norm_num [weightWithout131071, ratio, b421Remote53887, b53887Remote]
  by_cases h211 : p = 211
  · subst p; norm_num [weightWithout131071, ratio, b211Remote53887, b421Remote53887, b53887Remote]
  simpa only [weightWithout131071, if_neg hn, if_neg h7, if_neg h13, if_neg h176383,
    if_neg h53887, if_neg h421, if_neg h211] using weight_third_bounds hp h31 h8191

/-- In the 53887 branch, the simple supplier bounds force 131071. -/
theorem mem_131071_of_53887_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (hm39 : 39 ≤ m)
    (source13 : ∀ p ∈ P, 13 ∣ p + 1 → p = 176383 ∨ 350000 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 55180287 ≤ p) : 131071 ∈ P := by
  classical
  by_contra hn
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightWithout131071
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_without_131071_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp)) (fun h => hn (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hcm : c ≠ 131071 := fun h => hn (h ▸ hc)
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightWithout131071, b7Without131071, b13Without131071, b176383]
    by_cases h13 : c = 13
    · subst c
      rcases source13 p hp hd with rfl | hfar
      · norm_num [β, weightWithout131071, b13Without131071, b176383]
      · exact far_step (c := 13) (N := 350000) (by decide) hfar hwp
          (by norm_num [β, weightWithout131071, b13Without131071, b176383, ratio])
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 3174893) (by decide)
        (supplier_176383_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [β, weightWithout131071, b176383, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [β, weightWithout131071, weightThird, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightWithout131071, b211Remote53887, b421Remote53887, b53887Remote, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightWithout131071, b421Remote53887, b53887Remote, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 55180287) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightWithout131071, b53887Remote, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightWithout131071, hcm, weightThird, b13567, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightWithout131071, weightThird, weight, b3391, b6781]
    by_cases h6781 : c = 6781
    · subst c
      exact far_step (c := 6781) (N := 216991) (by decide)
        (BranchSupplierCutoffs.supplier_6781_lower hP hzP E hm4 hm he3 hp hd) hwp
        (by norm_num [β, weightWithout131071, hcm, weightThird, weight, b6781, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightWithout131071, weightThird, weight, ratio, hcm,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383, b127]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout131071, weightThird, weight, ratio, b211Remote53887, b421Remote53887,
        b53887Remote, b3391, b6781, b13567]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), β x ≤ C := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hMC
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), β x ≤ D := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hLD
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hMC p hp)) (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hLD p hp)) (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, β x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383,
      b127, b211Remote53887, b421Remote53887, b53887Remote, b3391, b6781, b13567]
  exact table_close hm39 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum




private def b4194271Near53887 : ℚ := (4194272 / 4194271) * ratio 33554167
private def b131071Near53887 : ℚ := (131072 / 131071) * b4194271Near53887
private def b6781Without216991 : ℚ := (6782 / 6781) * ratio 1722373
private def b3391Without216991 : ℚ := (3392 / 3391) * b6781Without216991

private def weightWithout216991 (p : ℕ) : ℚ :=
  if p = 216991 then 1 else
  if p = 131071 then b131071Near53887 else if p = 4194271 then b4194271Near53887 else
  if p = 6781 then b6781Without216991 else if p = 3391 then b3391Without216991 else weightWithout131071 p

private theorem weight_without_216991_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (hn : p ≠ 216991) :
    1 + 1 / (p : ℚ) ≤ weightWithout216991 p ∧ weightWithout216991 p ≤ ratio p := by
  by_cases h131071 : p = 131071
  · subst p; norm_num [weightWithout216991, ratio, b131071Near53887, b4194271Near53887]
  by_cases h4194271 : p = 4194271
  · subst p; norm_num [weightWithout216991, ratio, b4194271Near53887]
  by_cases h6781 : p = 6781
  · subst p; norm_num [weightWithout216991, ratio, b6781Without216991]
  by_cases h3391 : p = 3391
  · subst p; norm_num [weightWithout216991, ratio, b3391Without216991, b6781Without216991]
  simpa only [weightWithout216991, if_neg hn, if_neg h131071, if_neg h4194271,
    if_neg h6781, if_neg h3391] using weight_without_131071_bounds hp h31 h8191 h131071

/-- The sharpened source bounds in the 53887 branch force 216991. -/
theorem mem_216991_of_53887_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (hm39 : 39 ≤ m)
    (source13 : ∀ p ∈ P, 13 ∣ p + 1 → p = 176383 ∨ 350000 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 55180287 ≤ p)
    (source131071 : ∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 13631383 ≤ p)
    (source4194271 : ∀ p ∈ P, 4194271 ∣ p + 1 → 33554167 ≤ p)
    (source6781 : ∀ p ∈ P, 6781 ∣ p + 1 → p = 216991 ∨ 1722373 ≤ p) :
    216991 ∈ P := by
  classical
  by_contra hn
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hn3301 : 3301 ∉ P := fun h =>
    Required3301Or3391.not_both_3301_and_3391 hP hzP E hm4 hm he3 h127P h421P h h3391P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightWithout216991
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_without_216991_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp)) (fun h => hn (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hcm : c ≠ 216991 := fun h => hn (h ▸ hc)
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightWithout216991, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightWithout216991, weightWithout131071, b7Without131071, b13Without131071, b176383]
    by_cases h13 : c = 13
    · subst c
      rcases source13 p hp hd with rfl | hfar
      · norm_num [β, weightWithout216991, weightWithout131071, b13Without131071, b176383]
      · exact far_step (c := 13) (N := 350000) (by decide) hfar hwp
          (by norm_num [β, weightWithout216991, weightWithout131071, b13Without131071, b176383, ratio])
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 3174893) (by decide)
        (supplier_176383_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [β, weightWithout216991, weightWithout131071, b176383, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases supplier_127_eq_or_large_fast hP hzP E hm4 hm he3 h127P h421P hp hd with rfl | hfar
      · exact (hn3301 hp).elim
      · exact far_step (c := 127) (N := 430783) (by decide) hfar hwp
          (by norm_num [β, weightWithout216991, weightWithout131071, weightThird, weight, b127, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightWithout216991, weightWithout131071, b211Remote53887, b421Remote53887, b53887Remote, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightWithout216991, weightWithout131071, b421Remote53887, b53887Remote, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 55180287) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightWithout216991, weightWithout131071, b53887Remote, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightWithout216991, weightWithout131071, hcm, weightThird, b13567, ratio])
    by_cases h131071 : c = 131071
    · subst c
      rcases source131071 p hp hd with rfl | hfar
      · norm_num [β, weightWithout216991, b131071Near53887, b4194271Near53887, ratio]
      · exact far_step (c := 131071) (N := 13631383) (by decide) hfar hwp
          (by norm_num [β, weightWithout216991, b131071Near53887, b4194271Near53887, ratio])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide) (source4194271 p hp hd) hwp
        (by norm_num [β, weightWithout216991, b4194271Near53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightWithout216991, b3391Without216991, b6781Without216991, ratio]
    by_cases h6781 : c = 6781
    · subst c
      rcases source6781 p hp hd with rfl | hfar
      · exact (hn hp).elim
      · exact far_step (c := 6781) (N := 1722373) (by decide) hfar hwp
          (by norm_num [β, weightWithout216991, b6781Without216991, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightWithout216991, weightWithout131071, weightThird, weight, ratio, hcm,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383, h131071, h4194271])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383, b127, b131071Near53887, b4194271Near53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b211Remote53887, b421Remote53887,
        b53887Remote, b3391Without216991, b6781Without216991, b13567, b131071Near53887, b4194271Near53887]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), β x ≤ C := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hMC
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), β x ≤ D := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hLD
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hMC p hp)) (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hLD p hp)) (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, β x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383,
      b127, b211Remote53887, b421Remote53887, b53887Remote, b3391Without216991, b6781Without216991, b13567, b131071Near53887, b4194271Near53887]
  exact table_close hm39 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum

private def b1438207With53887 : ℚ := (1438208 / 1438207) * ratio 37393381

private def weightWithout524287With53887 (p : ℕ) : ℚ :=
  if p = 524287 then 1 else if p = 216991 then b216991Sharp else
  if p = 6781 then b6781Sharp else if p = 3391 then b3391Sharp else
  if p = 433981 then b433981 else if p = 127 then b127Sharp else
  if p = 430783 then b430783 else if p = 1438207 then b1438207With53887 else
  weightWithout216991 p

private theorem weight_without_524287_with_53887_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (h524287 : p ≠ 524287) :
    1 + 1 / (p : ℚ) ≤ weightWithout524287With53887 p ∧
      weightWithout524287With53887 p ≤ ratio p := by
  by_cases h216991 : p = 216991
  · subst p
    norm_num [weightWithout524287With53887, ratio, b216991Sharp, b433981]
  by_cases h6781 : p = 6781
  · subst p
    norm_num [weightWithout524287With53887, ratio, b6781Sharp, b216991Sharp, b433981]
  by_cases h3391 : p = 3391
  · subst p
    norm_num [weightWithout524287With53887, ratio, b3391Sharp, b6781Sharp, b216991Sharp, b433981]
  by_cases h433981 : p = 433981
  · subst p
    norm_num [weightWithout524287With53887, ratio, b433981]
  by_cases h127 : p = 127
  · subst p
    norm_num [weightWithout524287With53887, ratio, b127Sharp, b430783]
  by_cases h430783 : p = 430783
  · subst p
    norm_num [weightWithout524287With53887, ratio, b430783]
  by_cases h1438207 : p = 1438207
  · subst p
    norm_num [weightWithout524287With53887, ratio, b1438207With53887]
  simpa only [weightWithout524287With53887, if_neg h524287, if_neg h216991, if_neg h6781,
    if_neg h3391, if_neg h433981, if_neg h127, if_neg h430783, if_neg h1438207] using
      weight_without_216991_bounds hp h31 h8191 h216991

private theorem close_53887_weight_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm39 : 39 ≤ m) (he : 32 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ratio c → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p)
    (hLD : ∀ p ∈ leafExceptions, 1 ≤ β p)
    (hnum : (1 + 1 / (2 : ℚ) ^ 39) *
      (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (((∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)) *
       ((∏ p ∈ leafExceptions, β p) * leafTailSharp)) < 2) : False := by
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 53 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ β x ∧ β x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hpos : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨by linarith, h2⟩
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hM : ∏ x ∈ L.filter (fun x => ¬ 53 ∣ x + 1), β x ≤ C := by
    apply mersenne_product_sharp
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hLx, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hLx c hc h2 hd ▸ hd))
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hMC
  have hZ : ∏ x ∈ L.filter (fun x => 53 ∣ x + 1), β x ≤ D := by
    apply leaf_cap_sharp_for_weight
    · exact fun x hx => hL x (Finset.mem_filter.mp hx).1
    · exact fun x hx => ⟨(Finset.mem_filter.mp hx).2, hf x (Finset.mem_filter.mp hx).1⟩
    · exact fun x hx => hβ x (Finset.mem_filter.mp hx).1
    · exact hLD
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hMC p hp)) (by norm_num)
  have hD0 : 0 ≤ D := mul_nonneg
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hLD p hp)) (by norm_num [leafTailSharp])
  have hX : ∏ x ∈ L, β x ≤ C * D := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 53 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hC0
  exact table_close hm39 (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity)))
    (by positivity) (kk_le (by decide : 1 ≤ (53 : ℕ)) (le_refl 53) he)
    hC0 hD0 (le_refl _) hnum

/-- In the 53887 branch, the balance forces the Mersenne prime 524287. -/
theorem mem_524287_of_53887_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (hm39 : 39 ≤ m)
    (source13 : ∀ p ∈ P, 13 ∣ p + 1 → p = 176383 ∨ 350000 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 55180287 ≤ p)
    (source131071 : ∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 13631383 ≤ p)
    (source4194271 : ∀ p ∈ P, 4194271 ∣ p + 1 → 33554167 ≤ p)
    (h216991P : 216991 ∈ P)
    (source216991 : ∀ p ∈ P, 216991 ∣ p + 1 → p = 433981 ∨ 6943711 ≤ p)
    (source127 : ∀ p ∈ P, 127 ∣ p + 1 → p = 430783 ∨ 650000 ≤ p)
    (source433981 : ∀ p ∈ P, 433981 ∣ p + 1 → 3471847 ≤ p)
    (source1438207 : ∀ p ∈ P, 1438207 ∣ p + 1 → 37393381 ≤ p) :
    524287 ∈ P := by
  classical
  by_contra hn524287
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightWithout524287With53887
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_without_524287_with_53887_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp)) (fun h => hn524287 (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hcm : c ≠ 524287 := fun h => hn524287 (h ▸ hc)
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b7Without131071, b13Without131071, b176383]
    by_cases h13 : c = 13
    · subst c
      rcases source13 p hp hd with rfl | hfar
      · norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b13Without131071, b176383]
      · exact far_step (c := 13) (N := 350000) (by decide) hfar hwp
          (by norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b13Without131071, b176383, ratio])
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 3174893) (by decide)
        (supplier_176383_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b176383, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases source127 p hp hd with rfl | hfar
      · norm_num [β, weightWithout524287With53887, b127Sharp, b430783]
      · exact far_step (c := 127) (N := 650000) (by decide) hfar hwp
          (by norm_num [β, weightWithout524287With53887, b127Sharp, b430783, ratio])
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 2584697) (by decide)
        (supplier_430783_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [β, weightWithout524287With53887, b430783, ratio])
    by_cases h1438207 : c = 1438207
    · subst c
      exact far_step (c := 1438207) (N := 37393381) (by decide) (source1438207 p hp hd) hwp
        (by norm_num [β, weightWithout524287With53887, b1438207With53887, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b211Remote53887, b421Remote53887, b53887Remote, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b421Remote53887, b53887Remote, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 55180287) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, b53887Remote, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, hcm, weightThird, b13567, ratio])
    by_cases h131071 : c = 131071
    · subst c
      rcases source131071 p hp hd with rfl | hfar
      · norm_num [β, weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio]
      · exact far_step (c := 131071) (N := 13631383) (by decide) hfar hwp
          (by norm_num [β, weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide) (source4194271 p hp hd) hwp
        (by norm_num [β, weightWithout524287With53887, weightWithout216991, b4194271Near53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightWithout524287With53887, b3391Sharp, b6781Sharp, b216991Sharp, b433981, ratio]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [β, weightWithout524287With53887, b6781Sharp, b216991Sharp, b433981, ratio]
    by_cases h216991 : c = 216991
    · subst c
      rcases source216991 p hp hd with rfl | hfar
      · norm_num [β, weightWithout524287With53887, b216991Sharp, b433981]
      · exact far_step (c := 216991) (N := 6943711) (by decide) hfar hwp
          (by norm_num [β, weightWithout524287With53887, b216991Sharp, b433981, ratio])
    by_cases h433981 : c = 433981
    · subst c
      exact far_step (c := 433981) (N := 3471847) (by decide) (source433981 p hp hd) hwp
        (by norm_num [β, weightWithout524287With53887, b433981, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightWithout524287With53887, weightWithout216991,
      weightWithout131071, weightThird, weight, ratio, hcm,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383, h131071, h4194271, h216991, h430783, h1438207, h433981])).elim
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383, b127Sharp, b430783, b131071Near53887, b4194271Near53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b211Remote53887, b421Remote53887,
        b53887Remote, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, b1438207With53887, b131071Near53887, b4194271Near53887]
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383,
      b127Sharp, b430783, b211Remote53887, b421Remote53887, b53887Remote, b3391Sharp, b6781Sharp, b216991Sharp, b433981, b13567, b1438207With53887, b131071Near53887, b4194271Near53887]
  exact close_53887_weight_balance hP hK E hm39 he β hBd h4 hMC hLD hnum

private def b430783With53887 : ℚ := (430784 / 430783) * ratio 12923489
private def b127With53887 : ℚ := (128 / 127) * b430783With53887
private def b1048573With53887 : ℚ := (1048574 / 1048573) * ratio 46137211
private def b524287With53887 : ℚ := (524288 / 524287) * b1048573With53887

private def weightWithout433981With53887 (p : ℕ) : ℚ :=
  if p = 433981 then 1 else if p = 524287 then b524287With53887 else
  if p = 1048573 then b1048573With53887 else if p = 127 then b127With53887 else
  if p = 430783 then b430783With53887 else if p = 3391 then b3391Without433981 else
  if p = 6781 then b6781Without433981 else if p = 216991 then b216991Far else
  weightWithout524287With53887 p

private theorem weight_without_433981_with_53887_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) (h433981 : p ≠ 433981) :
    1 + 1 / (p : ℚ) ≤ weightWithout433981With53887 p ∧ weightWithout433981With53887 p ≤ ratio p := by
  by_cases h524287 : p = 524287
  · subst p
    norm_num [weightWithout433981With53887, ratio, b524287With53887, b1048573With53887]
  by_cases h1048573 : p = 1048573
  · subst p
    norm_num [weightWithout433981With53887, ratio, b1048573With53887]
  by_cases h127 : p = 127
  · subst p
    norm_num [weightWithout433981With53887, ratio, b127With53887, b430783With53887]
  by_cases h430783 : p = 430783
  · subst p
    norm_num [weightWithout433981With53887, ratio, b430783With53887]
  by_cases h3391 : p = 3391
  · subst p
    norm_num [weightWithout433981With53887, ratio, b3391Without433981, b6781Without433981, b216991Far]
  by_cases h6781 : p = 6781
  · subst p
    norm_num [weightWithout433981With53887, ratio, b6781Without433981, b216991Far]
  by_cases h216991 : p = 216991
  · subst p
    norm_num [weightWithout433981With53887, ratio, b216991Far]
  simpa only [weightWithout433981With53887, if_neg h433981, if_neg h524287,
    if_neg h1048573, if_neg h127, if_neg h430783, if_neg h3391, if_neg h6781, if_neg h216991] using
    weight_without_524287_with_53887_bounds hp h31 h8191 h524287

/-- Using the refined source bounds, the balance in the 53887 branch forces 433981. -/
theorem mem_433981_of_53887_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (hm39 : 39 ≤ m)
    (source13 : ∀ p ∈ P, 13 ∣ p + 1 → p = 176383 ∨ 350000 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 55180287 ≤ p)
    (source131071 : ∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 13631383 ≤ p)
    (source4194271 : ∀ p ∈ P, 4194271 ∣ p + 1 → 33554167 ≤ p)
    (h216991P : 216991 ∈ P)
    (source216991 : ∀ p ∈ P, 216991 ∣ p + 1 → p = 433981 ∨ 6943711 ≤ p)
    (source127 : ∀ p ∈ P, 127 ∣ p + 1 → p = 430783 ∨ 1500000 ≤ p)
    (source430783 : ∀ p ∈ P, 430783 ∣ p + 1 → 12923489 ≤ p)
    (source524287 : ∀ p ∈ P, 524287 ∣ p + 1 → p = 1048573 ∨ 16777183 ≤ p)
    (source1048573 : ∀ p ∈ P, 1048573 ∣ p + 1 → 46137211 ≤ p)
    (source1438207 : ∀ p ∈ P, 1438207 ∣ p + 1 → 37393381 ≤ p) :
    433981 ∈ P := by
  classical
  by_contra hn433981
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightWithout433981With53887
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_without_433981_with_53887_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp)) (fun h => hn433981 (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    have hcm : c ≠ 433981 := fun h => hn433981 (h ▸ hc)
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b7Without131071, b13Without131071, b176383]
    by_cases h13 : c = 13
    · subst c
      rcases source13 p hp hd with rfl | hfar
      · norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b13Without131071, b176383]
      · exact far_step (c := 13) (N := 350000) (by decide) hfar hwp
          (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b13Without131071, b176383, ratio])
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 3174893) (by decide)
        (supplier_176383_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b176383, ratio])
    by_cases h127 : c = 127
    · subst c
      rcases source127 p hp hd with rfl | hfar
      · norm_num [β, weightWithout433981With53887, b127With53887, b430783With53887]
      · exact far_step (c := 127) (N := 1500000) (by decide) hfar hwp
          (by norm_num [β, weightWithout433981With53887, b127With53887, b430783With53887, ratio])
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 12923489) (by decide)
        (source430783 p hp hd) hwp
        (by norm_num [β, weightWithout433981With53887, b430783With53887, ratio])
    by_cases h1438207 : c = 1438207
    · subst c
      exact far_step (c := 1438207) (N := 37393381) (by decide) (source1438207 p hp hd) hwp
        (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887,
          b1438207With53887, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b211Remote53887, b421Remote53887, b53887Remote, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b421Remote53887, b53887Remote, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 55180287) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, b53887Remote, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, hcm, weightThird, b13567, ratio])
    by_cases h131071 : c = 131071
    · subst c
      rcases source131071 p hp hd with rfl | hfar
      · norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio]
      · exact far_step (c := 131071) (N := 13631383) (by decide) hfar hwp
          (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide) (source4194271 p hp hd) hwp
        (by norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, b4194271Near53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightWithout433981With53887, b3391Without433981, b6781Without433981, b216991Far, ratio]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [β, weightWithout433981With53887, b6781Without433981, b216991Far, ratio]
    by_cases h216991 : c = 216991
    · subst c
      have hfar := (source216991 p hp hd).resolve_left (fun h => hn433981 (h ▸ hp))
      exact far_step (c := 216991) (N := 6943711) (by decide) hfar hwp
        (by norm_num [β, weightWithout433981With53887, b216991Far, ratio])
    by_cases h524287 : c = 524287
    · subst c
      rcases source524287 p hp hd with rfl | hfar
      · norm_num [β, weightWithout433981With53887, b524287With53887, b1048573With53887]
      · exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
          (by norm_num [β, weightWithout433981With53887, b524287With53887, b1048573With53887, ratio])
    by_cases h1048573 : c = 1048573
    · subst c
      exact far_step (c := 1048573) (N := 46137211) (by decide) (source1048573 p hp hd) hwp
        (by norm_num [β, weightWithout433981With53887, b1048573With53887, ratio])
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991,
      weightWithout131071, weightThird, weight, ratio, hcm,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383, h131071, h4194271, h216991, h430783, h1438207, h524287, h1048573])).elim
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383, b127With53887, b430783With53887, b524287With53887, b1048573With53887, b131071Near53887, b4194271Near53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b211Remote53887, b421Remote53887,
        b53887Remote, b3391Without433981, b6781Without433981, b216991Far, b13567, b1438207With53887, b131071Near53887, b4194271Near53887]
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightWithout433981With53887, weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071, b13Without131071, b176383,
      b127With53887, b430783With53887, b524287With53887, b1048573With53887, b211Remote53887, b421Remote53887, b53887Remote, b3391Without433981, b6781Without433981, b216991Far, b13567, b1438207With53887, b131071Near53887, b4194271Near53887]
  exact close_53887_weight_balance hP hK E hm39 he β hBd h4 hMC hLD hnum

private def b3471847Remote : ℚ := (3471848 / 3471847) * ratio 90268021
private def b433981Chained : ℚ := (433982 / 433981) * b3471847Remote
private def b216991Chained : ℚ := (216992 / 216991) * b433981Chained
private def b6781Chained : ℚ := (6782 / 6781) * b216991Chained
private def b3391Chained : ℚ := (3392 / 3391) * b6781Chained
private def b127NoSmall : ℚ := (128 / 127) * ratio 1500000
private def b524287NoSmall : ℚ := (524288 / 524287) * ratio 16777183

private def weightWith433981NoSmall (p : ℕ) : ℚ :=
  if p = 3471847 then b3471847Remote else if p = 433981 then b433981Chained else
  if p = 216991 then b216991Chained else if p = 6781 then b6781Chained else
  if p = 3391 then b3391Chained else if p = 127 then b127NoSmall else
  if p = 524287 then b524287NoSmall else weightWithout433981With53887 p

private theorem weight_with_433981_no_small_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightWith433981NoSmall p ∧ weightWith433981NoSmall p ≤ ratio p := by
  by_cases h3471847 : p = 3471847
  · subst p
    norm_num [weightWith433981NoSmall, b3471847Remote, ratio]
  by_cases h433981 : p = 433981
  · subst p
    norm_num [weightWith433981NoSmall, b433981Chained, b3471847Remote, ratio]
  by_cases h216991 : p = 216991
  · subst p
    norm_num [weightWith433981NoSmall, b216991Chained, b433981Chained, b3471847Remote, ratio]
  by_cases h6781 : p = 6781
  · subst p
    norm_num [weightWith433981NoSmall, b6781Chained, b216991Chained, b433981Chained,
      b3471847Remote, ratio]
  by_cases h3391 : p = 3391
  · subst p
    norm_num [weightWith433981NoSmall, b3391Chained, b6781Chained, b216991Chained,
      b433981Chained, b3471847Remote, ratio]
  by_cases h127 : p = 127
  · subst p
    norm_num [weightWith433981NoSmall, b127NoSmall, ratio]
  by_cases h524287 : p = 524287
  · subst p
    norm_num [weightWith433981NoSmall, b524287NoSmall, ratio]
  simpa only [weightWith433981NoSmall, if_neg h3471847, if_neg h433981,
    if_neg h216991, if_neg h6781, if_neg h3391, if_neg h127, if_neg h524287] using
    weight_without_433981_with_53887_bounds hp h31 h8191 h433981

/-- The product balance with 433981 forces one of the two small suppliers. -/
theorem mem_430783_or_1048573_of_53887_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (h216991P : 216991 ∈ P) (h433981P : 433981 ∈ P)
    (hm39 : 39 ≤ m)
    (source13 : ∀ p ∈ P, 13 ∣ p + 1 → p = 176383 ∨ 350000 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 55180287 ≤ p)
    (source131071 : ∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 13631383 ≤ p)
    (source4194271 : ∀ p ∈ P, 4194271 ∣ p + 1 → 33554167 ≤ p)
    (source127 : ∀ p ∈ P, 127 ∣ p + 1 → p = 430783 ∨ 1500000 ≤ p)
    (source524287 : ∀ p ∈ P, 524287 ∣ p + 1 → p = 1048573 ∨ 16777183 ≤ p)
    (source433981 : ∀ p ∈ P, 433981 ∣ p + 1 → p = 3471847 ∨ 222198271 ≤ p)
    (source3471847 : ∀ p ∈ P, 3471847 ∣ p + 1 → 90268021 ≤ p)
    (source1438207 : ∀ p ∈ P, 1438207 ∣ p + 1 → 37393381 ≤ p) :
    430783 ∈ P ∨ 1048573 ∈ P := by
  classical
  by_contra! hAbsent
  obtain ⟨hn430783, hn1048573⟩ := hAbsent
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightWith433981NoSmall
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_with_433981_no_small_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ratio c → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b7Without131071, b13Without131071, b176383]
    by_cases h13 : c = 13
    · subst c
      rcases source13 p hp hd with rfl | hfar
      · norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, b13Without131071, b176383]
      · exact far_step (c := 13) (N := 350000) (by decide) hfar hwp
          (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
            weightWithout524287With53887, weightWithout216991, weightWithout131071,
            b13Without131071, b176383, ratio])
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 3174893) (by decide)
        (supplier_176383_lower (hP p hp).1 (hP p hp).2 hd) hwp
        (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, b176383, ratio])
    by_cases h127 : c = 127
    · subst c
      have hfar := (source127 p hp hd).resolve_left (fun h => hn430783 (h ▸ hp))
      exact far_step (c := 127) (N := 1500000) (by decide) hfar hwp
        (by norm_num [β, weightWith433981NoSmall, b127NoSmall, ratio])
    by_cases h430783 : c = 430783
    · subst c
      exact (hn430783 hc).elim
    by_cases h1438207 : c = 1438207
    · subst c
      exact far_step (c := 1438207) (N := 37393381) (by decide) (source1438207 p hp hd) hwp
        (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, b1438207With53887, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b211Remote53887, b421Remote53887, b53887Remote, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b421Remote53887, b53887Remote, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 55180287) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, b53887Remote, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, b13567, ratio])
    by_cases h131071 : c = 131071
    · subst c
      rcases source131071 p hp hd with rfl | hfar
      · norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio]
      · exact far_step (c := 131071) (N := 13631383) (by decide) hfar hwp
          (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
            weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide) (source4194271 p hp hd) hwp
        (by norm_num [β, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, b4194271Near53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightWith433981NoSmall, b3391Chained, b6781Chained,
        b216991Chained, b433981Chained, b3471847Remote, ratio]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [β, weightWith433981NoSmall, b6781Chained, b216991Chained, b433981Chained, b3471847Remote, ratio]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (hP _ h216991P).1 (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [β, weightWith433981NoSmall, b216991Chained, b433981Chained, b3471847Remote, ratio]
    by_cases h433981 : c = 433981
    · subst c
      rcases source433981 p hp hd with rfl | hfar
      · norm_num [β, weightWith433981NoSmall, b433981Chained, b3471847Remote, ratio]
      · exact far_step (c := 433981) (N := 222198271) (by decide) hfar hwp
          (by norm_num [β, weightWith433981NoSmall, b433981Chained, b3471847Remote, ratio])
    by_cases h3471847 : c = 3471847
    · subst c
      exact far_step (c := 3471847) (N := 90268021) (by decide) (source3471847 p hp hd) hwp
        (by norm_num [β, weightWith433981NoSmall, b3471847Remote, ratio])
    by_cases h524287 : c = 524287
    · subst c
      have hfar := (source524287 p hp hd).resolve_left (fun h => hn1048573 (h ▸ hp))
      exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
        (by norm_num [β, weightWith433981NoSmall, b524287NoSmall, ratio])
    by_cases h1048573 : c = 1048573
    · subst c
      exact (hn1048573 hc).elim
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightWith433981NoSmall, weightWithout433981With53887,
      weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383,
      h131071, h4194271, h216991, h430783, h1438207, h524287, h1048573, h433981, h3471847])).elim
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
        weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071,
        b13Without131071, b176383, b127NoSmall, b524287NoSmall, b131071Near53887, b4194271Near53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
        weightWithout216991, weightWithout131071, weightThird, weight, ratio, b211Remote53887,
        b421Remote53887, b53887Remote, b3391Chained, b6781Chained, b216991Chained, b433981Chained,
        b3471847Remote, b13567, b1438207With53887]
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
      weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7Without131071,
      b13Without131071, b176383, b127NoSmall, b524287NoSmall, b211Remote53887, b421Remote53887,
      b53887Remote, b3391Chained, b6781Chained, b216991Chained, b433981Chained, b3471847Remote,
      b13567, b1438207With53887, b131071Near53887, b4194271Near53887]
  exact close_53887_weight_balance hP hK E hm39 he β hBd h4 hMC hLD hnum

private def b13With430783No176383 : ℚ := (14 / 13) * ratio 400000
private def b7With430783No176383 : ℚ := (8 / 7) * b13With430783No176383
private def b430783Remote : ℚ := (430784 / 430783) * ratio 4748951791
private def b127With430783Remote : ℚ := (128 / 127) * b430783Remote
private def b352741Remote : ℚ := (352742 / 352741) * ratio 7054819

private def weightWith430783No176383 (p : ℕ) : ℚ :=
  if p = 7 then b7With430783No176383 else if p = 13 then b13With430783No176383 else
  if p = 127 then b127With430783Remote else if p = 430783 then b430783Remote else
  if p = 352741 then b352741Remote else weightWith433981NoSmall p

private theorem weight_with_430783_no_176383_bounds {p : ℕ} (hp : 2 ≤ p)
    (h31 : p ≠ 31) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weightWith430783No176383 p ∧ weightWith430783No176383 p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [weightWith430783No176383, b7With430783No176383, b13With430783No176383, ratio]
  by_cases h13 : p = 13
  · subst p
    norm_num [weightWith430783No176383, b13With430783No176383, ratio]
  by_cases h127 : p = 127
  · subst p
    norm_num [weightWith430783No176383, b127With430783Remote, b430783Remote, ratio]
  by_cases h430783 : p = 430783
  · subst p
    norm_num [weightWith430783No176383, b430783Remote, ratio]
  by_cases h352741 : p = 352741
  · subst p
    norm_num [weightWith430783No176383, b352741Remote, ratio]
  simpa only [weightWith430783No176383, if_neg h7, if_neg h13, if_neg h127,
    if_neg h430783, if_neg h352741] using weight_with_433981_no_small_bounds hp h31 h8191

/-- With 430783 present and 1048573 absent, the product balance forces 176383. -/
theorem mem_176383_of_430783_supplier_bounds {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (h216991P : 216991 ∈ P) (h433981P : 433981 ∈ P)
    (hm39 : 39 ≤ m) (h430783P : 430783 ∈ P) (hn1048573 : 1048573 ∉ P)
    (source13 : ∀ p ∈ P, 13 ∣ p + 1 → p = 176383 ∨ p = 352741 ∨ 400000 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 55180287 ≤ p)
    (source131071 : ∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 13631383 ≤ p)
    (source4194271 : ∀ p ∈ P, 4194271 ∣ p + 1 → 33554167 ≤ p)
    (source430783 : ∀ p ∈ P, 430783 ∣ p + 1 → 4748951791 ≤ p)
    (source352741 : ∀ p ∈ P, 352741 ∣ p + 1 → 7054819 ≤ p)
    (source524287 : ∀ p ∈ P, 524287 ∣ p + 1 → p = 1048573 ∨ 16777183 ≤ p)
    (source433981 : ∀ p ∈ P, 433981 ∣ p + 1 → p = 3471847 ∨ 222198271 ≤ p)
    (source3471847 : ∀ p ∈ P, 3471847 ∣ p + 1 → 90268021 ≤ p)
    (source1438207 : ∀ p ∈ P, 1438207 ∣ p + 1 → 37393381 ≤ p) :
    176383 ∈ P := by
  classical
  by_contra hn176383
  have he3 : 3 ≤ e := by omega
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightWith430783No176383
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_with_430783_no_176383_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ratio c → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightWith430783No176383, b7With430783No176383, b13With430783No176383]
    by_cases h13 : c = 13
    · subst c
      rcases source13 p hp hd with rfl | rfl | hfar
      · exact (hn176383 hp).elim
      · norm_num [β, weightWith430783No176383, b13With430783No176383, b352741Remote, ratio]
      · exact far_step (c := 13) (N := 400000) (by decide) hfar hwp
          (by norm_num [β, weightWith430783No176383, b13With430783No176383, ratio])
    by_cases h176383 : c = 176383
    · subst c
      exact (hn176383 hc).elim
    by_cases h352741 : c = 352741
    · subst c
      exact far_step (c := 352741) (N := 7054819) (by decide) (source352741 p hp hd) hwp
        (by norm_num [β, weightWith430783No176383, b352741Remote, ratio])
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [β, weightWith430783No176383, b127With430783Remote, b430783Remote, ratio]
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 4748951791) (by decide) (source430783 p hp hd) hwp
        (by norm_num [β, weightWith430783No176383, b430783Remote, ratio])
    by_cases h1438207 : c = 1438207
    · subst c
      exact far_step (c := 1438207) (N := 37393381) (by decide) (source1438207 p hp hd) hwp
        (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, b1438207With53887, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b211Remote53887, b421Remote53887, b53887Remote, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b421Remote53887, b53887Remote, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 55180287) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, b53887Remote, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, b13567, ratio])
    by_cases h131071 : c = 131071
    · subst c
      rcases source131071 p hp hd with rfl | hfar
      · norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio]
      · exact far_step (c := 131071) (N := 13631383) (by decide) hfar hwp
          (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
            weightWithout524287With53887, weightWithout216991, b131071Near53887, b4194271Near53887, ratio])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide) (source4194271 p hp hd) hwp
        (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, b4194271Near53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b3391Chained, b6781Chained,
        b216991Chained, b433981Chained, b3471847Remote, ratio]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b6781Chained, b216991Chained, b433981Chained, b3471847Remote, ratio]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (hP _ h216991P).1 (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b216991Chained, b433981Chained, b3471847Remote, ratio]
    by_cases h433981 : c = 433981
    · subst c
      rcases source433981 p hp hd with rfl | hfar
      · norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b433981Chained, b3471847Remote, ratio]
      · exact far_step (c := 433981) (N := 222198271) (by decide) hfar hwp
          (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b433981Chained, b3471847Remote, ratio])
    by_cases h3471847 : c = 3471847
    · subst c
      exact far_step (c := 3471847) (N := 90268021) (by decide) (source3471847 p hp hd) hwp
        (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b3471847Remote, ratio])
    by_cases h524287 : c = 524287
    · subst c
      have hfar := (source524287 p hp hd).resolve_left (fun h => hn1048573 (h ▸ hp))
      exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
        (by norm_num [β, weightWith430783No176383, weightWith433981NoSmall, b524287NoSmall, ratio])
    by_cases h1048573 : c = 1048573
    · subst c
      exact (hn1048573 hc).elim
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
      weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383, h352741,
      h131071, h4194271, h216991, h430783, h1438207, h524287, h1048573, h433981, h3471847])).elim
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
        weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7With430783No176383,
        b13With430783No176383, b127With430783Remote, b430783Remote,
        b13Without131071, b176383, b127NoSmall, b524287NoSmall, b131071Near53887, b4194271Near53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [β, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
        weightWithout216991, weightWithout131071, weightThird, weight, ratio, b211Remote53887,
        b421Remote53887, b53887Remote, b3391Chained, b6781Chained, b216991Chained, b433981Chained,
        b3471847Remote, b13567, b1438207With53887]
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
      weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7With430783No176383,
      b13With430783No176383, b127With430783Remote, b430783Remote,
      b13Without131071, b176383, b127NoSmall, b524287NoSmall, b211Remote53887, b421Remote53887,
      b53887Remote, b3391Chained, b6781Chained, b216991Chained, b433981Chained, b3471847Remote,
      b13567, b1438207With53887, b131071Near53887, b4194271Near53887]
  exact close_53887_weight_balance hP hK E hm39 he β hBd h4 hMC hLD hnum

end OMA.Erdos1052Z53With421.Branch6781
