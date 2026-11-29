import Erdos1052H2Z53LeafTailThroughFive
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg)
open private ratio from Erdos1052H2Z53With6781
open private extendedLeafExceptions
  prime_leaf_exponents_odd fourth_power_fiber_bound parityFiberFactor parity_fiber_factor_nonneg
  from Erdos1052H2Z53After16777183
private def sixFiberCutoffs : Fin 6 → ℕ := ![37, 26, 25, 20, 11, 10]

private def sixFiberDivisors : Fin 6 → Array ℕ := ![
  #[0, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 13, 3, 11, 3, 7, 3, 163, 3, 29, 3, 7, 3, 11, 3, 47, 3, 7, 3, 11953, 3, 37, 3, 7, 3, 13, 3],
  #[0, 41, 3, 23, 3, 7, 3, 167, 3, 0, 3, 7, 3, 2999, 3, 0, 3, 7, 3, 577, 3, 41, 3, 7, 3, 23, 3],
  #[0, 3, 11, 3, 29, 3, 7, 3, 3061, 3, 0, 3, 7, 3, 14197, 3, 43, 3, 7, 3, 293, 3, 11, 3, 7, 3],
  #[0, 7, 3, 4481, 3, 0, 3, 7, 3, 7841, 3, 5743, 3, 7, 3, 3767, 3, 23, 3, 7, 3],
  #[0, 3, 7, 3, 70621, 3, 59, 3, 7, 3, 11, 3],
  #[0, 8807, 3, 7, 3, 2017, 3, 31, 3, 7, 3]]

set_option maxRecDepth 12000 in
private theorem checked_small_leaf_value (j : Fin 6) : ∀ i : Fin 38,
    0 < (i : ℕ) → (i : ℕ) ≤ sixFiberCutoffs j →
    let p := 2 ^ (i : ℕ) * 53 ^ ((j : ℕ) + 1) - 1
    let d := (sixFiberDivisors j).getD i 0
    p ∈ extendedLeafExceptions ∨ (1 < d ∧ d < p ∧ d ∣ p) := by
  fin_cases j <;> decide +kernel

private theorem small_leaf_values_through_six (j : Fin 6) {k : ℕ}
    (hk : 1 ≤ k) (hks : k ≤ sixFiberCutoffs j)
    (hp : (2 ^ k * 53 ^ ((j : ℕ) + 1) - 1).Prime) :
    2 ^ k * 53 ^ ((j : ℕ) + 1) - 1 ∈ extendedLeafExceptions := by
  have hc : sixFiberCutoffs j < 38 := (show ∀ i : Fin 6, sixFiberCutoffs i < 38 by decide +kernel) j
  rcases checked_small_leaf_value j ⟨k, hks.trans_lt hc⟩ hk hks with h | ⟨hd1, hd2, hd3⟩
  · exact h
  · exact (Nat.not_prime_of_dvd_of_lt hd3 hd1 hd2 hp).elim

/-- Separate the first six fibers by parity and bound all remaining ones together. -/
private def leafTailThroughSix : ℚ :=
  parityFiberFactor 1 37 * parityFiberFactor 2 26 * parityFiberFactor 3 25 *
    parityFiberFactor 4 20 * parityFiberFactor 5 11 * parityFiberFactor 6 10 * (53 ^ 7 / (53 ^ 7 - 3))

/-- The factors outside the known exceptions in the 53-power leaf product
    have the improved rational bound through the sixth fiber. -/
private theorem leaf_tail_bound_through_six {R : Finset ℕ}
    (hRp : ∀ x ∈ R, x.Prime) (hRex : ∀ x ∈ R, x ∉ extendedLeafExceptions)
    (hform : ∀ x ∈ R, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 53 ^ j) :
    ∏ x ∈ R, ratio x ≤ leafTailThroughSix := by
  classical
  choose! K J hKJ using hform
  let g := fun x => min (J x) 7
  let D := fun j => R.filter (fun x => g x = j)
  have hmap : ∀ x ∈ R, g x ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
    intro x hx
    have h := (hKJ x hx).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton, g]
    omega
  have hsplit : ∏ x ∈ R, ratio x = ∏ j ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), ∏ x ∈ D j, ratio x :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  have hFiber {j s : ℕ} (hj1 : 1 ≤ j) (hj : j < 7)
      (hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * 53 ^ j - 1).Prime →
        2 ^ k * 53 ^ j - 1 ∈ extendedLeafExceptions)
      (hOdd : (s + 1 + j) % 2 = 1) (hpos : 3 ≤ 2 ^ (s + 1) * 53 ^ j) :
      ∏ x ∈ D j, ratio x ≤ parityFiberFactor j s := by
    apply fourth_power_fiber_bound hpos
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    have hjx : J x = j := by
      change min (J x) 7 = j at hgj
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
  have h1 := hFiber (j := 1) (s := 37) (by decide) (by decide)
    (fun _ => small_leaf_values_through_six 0) (by decide) (by decide)
  have h2 := hFiber (j := 2) (s := 26) (by decide) (by decide)
    (fun _ => small_leaf_values_through_six 1) (by decide) (by decide)
  have h3 := hFiber (j := 3) (s := 25) (by decide) (by decide)
    (fun _ => small_leaf_values_through_six 2) (by decide) (by decide)
  have h4 := hFiber (j := 4) (s := 20) (by decide) (by decide)
    (fun _ => small_leaf_values_through_six 3) (by decide) (by decide)
  have h5 := hFiber (j := 5) (s := 11) (by decide) (by decide)
    (fun _ => small_leaf_values_through_six 4) (by decide) (by decide)
  have h6 := hFiber (j := 6) (s := 10) (by decide) (by decide)
    (fun _ => small_leaf_values_through_six 5) (by decide) (by decide)
  have h7 : ∏ x ∈ D 7, ratio x ≤ (53 : ℚ) ^ 7 / ((53 : ℚ) ^ 7 - 3) := by
    apply zleaf_bound (z := 53) (by decide) 7 (by decide)
    intro x hx
    obtain ⟨hxR, hgj⟩ := Finset.mem_filter.mp hx
    change min (J x) 7 = 7 at hgj
    obtain ⟨hk, _, he⟩ := hKJ x hxR
    exact ⟨K x, J x, hk, by omega, he⟩
  have hn (j : ℕ) : 0 ≤ ∏ x ∈ D j, ratio x :=
    Finset.prod_nonneg fun x hx => B_nonneg (hRp x (Finset.mem_filter.mp hx).1).one_lt.le
  rw [hsplit, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have h67 := mul_le_mul h6 h7 (hn 7)
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (10 + 1) * 53 ^ 6))
  have h567 := mul_le_mul h5 h67 (mul_nonneg (hn 6) (hn 7))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (11 + 1) * 53 ^ 5))
  have h4567 := mul_le_mul h4 h567 (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7)))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (20 + 1) * 53 ^ 4))
  have h34567 := mul_le_mul h3 h4567 (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7))))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (25 + 1) * 53 ^ 3))
  have h234567 := mul_le_mul h2 h34567 (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7)))))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (26 + 1) * 53 ^ 2))
  have h1234567 := mul_le_mul h1 h234567 (mul_nonneg (hn 2) (mul_nonneg (hn 3) (mul_nonneg (hn 4) (mul_nonneg (hn 5) (mul_nonneg (hn 6) (hn 7))))))
    (parity_fiber_factor_nonneg (by decide : 3 ≤ 2 ^ (37 + 1) * 53 ^ 1))
  simpa only [leafTailThroughSix, mul_assoc] using h1234567

end OMA.Erdos1052Z53With421.Branch6781
