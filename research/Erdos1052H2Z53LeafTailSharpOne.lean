import Erdos1052H2Z53LeafTailThroughFive
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg)
open private ratio from Erdos1052H2Z53With6781
open private extendedLeafExceptions
  prime_leaf_exponents_odd fourth_power_fiber_bound parityFiberFactor parity_fiber_factor_nonneg
  from Erdos1052H2Z53After16777183
open private odd_of_prime_leaf small_leaf_values_sharp_1 small_leaf_values_sharp_2
  small_leaf_values_sharp_3 small_leaf_values_sharp_4 small_leaf_values_sharp_5
  from Erdos1052H2Z53LeafTailThroughFive

private theorem small_leaf_values_sharp_one_through_31 {k : ℕ} (hk : 1 ≤ k) (hks : k ≤ 31)
    (hp : (2 ^ k * 53 ^ 1 - 1).Prime) : 2 ^ k * 53 ^ 1 - 1 ∈ extendedLeafExceptions := by
  by_cases hl : k ≤ 27
  · exact small_leaf_values_sharp_1 hk hl hp
  have ho := odd_of_prime_leaf (by decide : 1 ≤ 1) hp
  rcases (show k = 28 ∨ k = 30 by clear * - hks hl ho; omega) with rfl | rfl
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 14227079167)
      (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 11953 ∣ 56908316671)
      (by decide) (by decide) hp).elim

/-- Parity bounds in the first five fibers, with the sixth-and-higher tail. -/
private def leafTailThroughFiveSharpOne : ℚ :=
  parityFiberFactor 1 31 * parityFiberFactor 2 22 * parityFiberFactor 3 17 *
    parityFiberFactor 4 12 * parityFiberFactor 5 5 * (53 ^ 6 / (53 ^ 6 - 3))

/-- The factors outside the known exceptions in the 53-power leaf product
    have the improved rational bound through the fifth fiber. -/
private theorem leaf_tail_bound_through_five_sharp_one {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ extendedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailThroughFiveSharpOne := by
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
  have h1 := hFiber (j := 1) (s := 31) (by decide) (by decide)
    (fun _ => small_leaf_values_sharp_one_through_31) (by decide) (by decide)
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
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (31 + 1) * 53 ^ 1))
  simpa only [leafTailThroughFiveSharpOne, mul_assoc] using h

end OMA.Erdos1052Z53With421.Branch6781
