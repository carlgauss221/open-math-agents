import Erdos1052H2Z53After16777183
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg)
open private ratio from Erdos1052H2Z53With6781
open private small_leaf_values_through_24 from Erdos1052H2Z53After4194271
open private extendedLeafExceptions leaf_base_subset_extended
  small_leaf_values_extended_2 small_leaf_values_extended_3 small_leaf_values_extended_4
  prime_leaf_exponents_odd fourth_power_fiber_bound parityFiberFactor parity_fiber_factor_nonneg
  from Erdos1052H2Z53After16777183

private theorem odd_of_prime_leaf {k j : ℕ} (hj : 1 ≤ j)
    (hp : (2 ^ k * 53 ^ j - 1).Prime) : (k + j) % 2 = 1 := by
  have hpos : 0 < (2 : ℕ) ^ k * 53 ^ j := by positivity
  exact prime_leaf_exponents_odd hp hj (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos))

private theorem small_leaf_values_sharp_1 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 27)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 24
  · exact leaf_base_subset_extended (small_leaf_values_through_24 hk hl hp)
  have ho := odd_of_prime_leaf (by decide : 1 ≤ 1) hp
  have heq : k = 26 := by clear * - hks hl ho; omega
  subst k
  exact (Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 3556769791) (by decide) (by decide) hp).elim

private theorem small_leaf_values_sharp_2 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 22)
    (hp : (2 ^ k * 53 ^ 2 - 1).Prime) : 2 ^ k * 53 ^ 2 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 18
  · exact small_leaf_values_extended_2 hk hl hp
  have ho := odd_of_prime_leaf (by decide : 1 ≤ 2) hp
  rcases (show k = 19 ∨ k = 21 by clear * - hks hl ho; omega) with rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 577 ∣ 1472724991) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 41 ∣ 5890899967) (by decide) (by decide) hp).elim

private theorem small_leaf_values_sharp_3 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 17)
    (hp : (2 ^ k * 53 ^ 3 - 1).Prime) : 2 ^ k * 53 ^ 3 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 13
  · exact small_leaf_values_extended_3 hk hl hp
  have ho := odd_of_prime_leaf (by decide : 1 ≤ 3) hp
  rcases (show k = 14 ∨ k = 16 by clear * - hks hl ho; omega) with rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 14197 ∣ 2439200767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 43 ∣ 9756803071) (by decide) (by decide) hp).elim

private theorem small_leaf_values_sharp_4 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 12)
    (hp : (2 ^ k * 53 ^ 4 - 1).Prime) : 2 ^ k * 53 ^ 4 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 8
  · exact small_leaf_values_extended_4 hk hl hp
  have ho := odd_of_prime_leaf (by decide : 1 ≤ 4) hp
  rcases (show k = 9 ∨ k = 11 by clear * - hks hl ho; omega) with rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7841 ∣ 4039926271) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5743 ∣ 16159705087) (by decide) (by decide) hp).elim

private theorem small_leaf_values_sharp_5 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 5)
    (hp : (2 ^ k * 53 ^ 5 - 1).Prime) : 2 ^ k * 53 ^ 5 - 1 ∈ extendedLeafExceptions := by
  have ho := odd_of_prime_leaf (by decide : 1 ≤ 5) hp
  rcases (show k = 2 ∨ k = 4 by clear * - hk hks ho; omega) with rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 1672781971) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 70621 ∣ 6691127887) (by decide) (by decide) hp).elim

/-- Parity bounds in the first five fibers, with the sixth-and-higher tail. -/
private def leafTailThroughFive : ℚ :=
  parityFiberFactor 1 27 * parityFiberFactor 2 22 * parityFiberFactor 3 17 *
    parityFiberFactor 4 12 * parityFiberFactor 5 5 * (53 ^ 6 / (53 ^ 6 - 3))

/-- The factors outside the known exceptions in the 53-power leaf product
    have the improved rational bound through the fifth fiber. -/
private theorem leaf_tail_bound_through_five {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ extendedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailThroughFive := by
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
  have hFiber {j s : ℕ} (hj1 : 1 ≤ j) (hj : j < 6)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ extendedLeafExceptions)
      (hOdd : (s + 1 + j) % 2 = 1) (hpos : 3 ≤ 2 ^ (s + 1) * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ parityFiberFactor j s := by
    apply fourth_power_fiber_bound hpos
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 6 = j at hgj
      omega
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    rw [hjx] at he
    have hkLarge : s < K x := by
      by_contra! hk'
      have hx' : x = 2 ^ K x * 53 ^ j - 1 := by clear * - he; omega
      exact hRex x hxR (hx'.symm ▸ hsmall (K x) hk hk' (hx' ▸ hRp x hxR))
    have hX := prime_leaf_exponents_odd (hRp x hxR) hj1 he
    let u := (K x - (s + 1)) / 2
    have hkShape : K x = s + 1 + 2 * u := by
      dsimp [u]
      clear * - hkLarge hOdd hX
      omega
    refine ⟨u, ?_⟩
    calc
      x + 1 = 2 ^ K x * 53 ^ j := he
      _ = (2 ^ (s + 1) * 53 ^ j) * 4 ^ u := by
        rw [hkShape, pow_add, pow_mul]
        norm_num
        ac_rfl
  have h1 := hFiber (j := 1) (s := 27) (by decide) (by decide)
    (fun _ => small_leaf_values_sharp_1) (by decide) (by decide)
  have h2 := hFiber (j := 2) (s := 22) (by decide) (by decide)
    (fun _ => small_leaf_values_sharp_2) (by decide) (by decide)
  have h3 := hFiber (j := 3) (s := 17) (by decide) (by decide)
    (fun _ => small_leaf_values_sharp_3) (by decide) (by decide)
  have h4 := hFiber (j := 4) (s := 12) (by decide) (by decide)
    (fun _ => small_leaf_values_sharp_4) (by decide) (by decide)
  have h5 := hFiber (j := 5) (s := 5) (by decide) (by decide)
    (fun _ => small_leaf_values_sharp_5) (by decide) (by decide)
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
  have h56 := mul_le_mul h5 h6 (hn 6) (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (5 + 1) * 53 ^ 5))
  have h456 := mul_le_mul h4 h56 (mul_nonneg (hn 5) (hn 6))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (12 + 1) * 53 ^ 4))
  have h3456 := mul_le_mul h3 h456 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (17 + 1) * 53 ^ 3))
  have h23456 := mul_le_mul h2 h3456
    (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6))))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (22 + 1) * 53 ^ 2))
  have h := mul_le_mul h1 h23456
    (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (hn 6)))))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (27 + 1) * 53 ^ 1))
  simpa only [leafTailThroughFive, mul_assoc] using h

end OMA.Erdos1052Z53With421.Branch6781
