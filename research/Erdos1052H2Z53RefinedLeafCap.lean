import Erdos1052H2Z53Without6781
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (zleaf_bound B_nonneg two_pow_mul_pow_of_odd_primes_eq)

open private ratio leafExceptions small_leaf_values_1 small_leaf_values_2 small_leaf_values_3
  shifted_fiber_bound split_product from Erdos1052H2Z53Without6781

/-- The initial 53-leaves certified through five exponent fibers. -/
def refinedLeafExceptions : Finset ℕ :=
  insert 92045311 (insert 152450047 (insert 252495391 leafExceptions))

private theorem original_leaf_exceptions_subset : leafExceptions ⊆ refinedLeafExceptions := by decide

private theorem refined_small_leaf_1 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 25)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 20
  · exact original_leaf_exceptions_subset (small_leaf_values_1 hk hOld hp)
  have hklo : 21 ≤ k := by omega
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

private theorem refined_small_leaf_2 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 21)
    (hp : (2 ^ k * 53 ^ 2 - 1).Prime) : 2 ^ k * 53 ^ 2 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 14
  · exact original_leaf_exceptions_subset (small_leaf_values_2 hk hOld hp)
  have hklo : 15 ≤ k := by omega
  interval_cases k
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 577) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 41) (by decide) (by decide) (by decide) hp).elim

private theorem refined_small_leaf_3 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 15)
    (hp : (2 ^ k * 53 ^ 3 - 1).Prime) : 2 ^ k * 53 ^ 3 - 1 ∈ refinedLeafExceptions := by
  by_cases hOld : k ≤ 9
  · exact original_leaf_exceptions_subset (small_leaf_values_3 hk hOld hp)
  have hklo : 10 ≤ k := by omega
  interval_cases k
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 14197) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

private theorem refined_small_leaf_4 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 11)
    (hp : (2 ^ k * 53 ^ 4 - 1).Prime) : 2 ^ k * 53 ^ 4 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 4481) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7841) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 5743) (by decide) (by decide) (by decide) hp).elim

private theorem refined_small_leaf_5 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 11)
    (hp : (2 ^ k * 53 ^ 5 - 1).Prime) : 2 ^ k * 53 ^ 5 - 1 ∈ refinedLeafExceptions := by
  interval_cases k
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 70621) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 59) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp).elim

/-- The contribution from the remaining leaves, with separate bounds for exponents one to five. -/
def refinedLeafTail : ℚ :=
  ((1778384896 / 1778384894) * ((5890899968 / 5890899966) * ((4878401536 / 4878401534) * ((16159705088 / 16159705086) * ((856464369664 / 856464369662) * (53 ^ 6 / (53 ^ 6 - 3)))))))

private theorem refined_leaf_tail_bound {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ refinedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ refinedLeafTail := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 6
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hL {j s : ℕ} (hj : j < 6)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ refinedLeafExceptions) (hpos : 3 ≤ 2 ^ s * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ (((2 ^ s * 53 ^ j : ℕ) : ℚ) / (((2 ^ s * 53 ^ j : ℕ) : ℚ) - 2)) := by
    refine shifted_fiber_bound hpos ?_
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 6 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    refine ⟨K x, ?_, he⟩
    by_contra! hk'
    have hx' : x = 2 ^ K x * 53 ^ j - 1 := by omega
    apply hRex x hxR
    rw [hx']
    exact hsmall (K x) hk hk' (hx' ▸ hRp x hxR)
  have h1 := hL (j := 1) (s := 25) (by decide) (fun _ => refined_small_leaf_1) (by decide)
  have h2 := hL (j := 2) (s := 21) (by decide) (fun _ => refined_small_leaf_2) (by decide)
  have h3 := hL (j := 3) (s := 15) (by decide) (fun _ => refined_small_leaf_3) (by decide)
  have h4 := hL (j := 4) (s := 11) (by decide) (fun _ => refined_small_leaf_4) (by decide)
  have h5 := hL (j := 5) (s := 11) (by decide) (fun _ => refined_small_leaf_5) (by decide)
  have h6 : ∏ x ∈ D 6, ratio x ≤ (53 : ℚ) ^ 6 / ((53 : ℚ) ^ 6 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 6 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 6 = 6 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num at h1 h2 h3 h4 h5 h6
  have h56 := mul_le_mul h5 h6 (hn 6) (by norm_num)
  have h456 := mul_le_mul h4 h56 (mul_nonneg (hn 5) (hn 6)) (by norm_num)
  have h3456 := mul_le_mul h3 h456 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))) (by norm_num)
  have h23456 := mul_le_mul h2 h3456
    (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))) (by norm_num)
  have h := mul_le_mul h1 h23456
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))))) (by norm_num)
  norm_num [refinedLeafTail] at h ⊢
  exact h

/-- A bound for weighted 53-leaves with the refined finite exceptions and tail. -/
theorem refined_leaf_cap_for_weight (β : ℕ → ℚ) {T : Finset ℕ}
    (hTp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hf : ∀ p ∈ T, 53 ∣ p + 1 ∧ (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 53))
    (hβ : ∀ p ∈ T, 1 ≤ β p ∧ β p ≤ ratio p)
    (hD : ∀ p ∈ refinedLeafExceptions, 1 ≤ β p) :
    ∏ p ∈ T, β p ≤ (∏ p ∈ refinedLeafExceptions, β p) * refinedLeafTail := by
  have hr (p : ℕ) (hp : p ∈ T.filter (fun p => p ∉ refinedLeafExceptions)) : p ∈ T :=
    (Finset.mem_filter.mp hp).1
  have htail := refined_leaf_tail_bound (fun p hp => (hTp p (hr p hp)).1)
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


end OMA.Erdos1052Z53With421.Branch8191
