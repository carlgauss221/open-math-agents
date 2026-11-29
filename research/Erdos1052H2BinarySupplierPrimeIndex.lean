import Erdos1052H2IndexRefinement16384

namespace OMA.Erdos1052H2BinarySupplierPrimeIndex

/-- Away from 5 and 13, the prime index of the sixth of the valuation
divides the predecessor of a prime from the binary factor. -/
theorem index_dvd_predecessor_of_binary_supplier {p q : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hq : q.Prime)
    (hqd : q ∣ 2 ^ (6 * p) + 1) :
    q = 5 ∨ q = 13 ∨ p ∣ q - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases hPeriod : p ∣ q - 1
  · exact Or.inr (Or.inr hPeriod)
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ (6 * p) + 1) q).mpr hqd
  push_cast at hz
  have hroot := eq_neg_of_add_eq_zero_left hz
  let u : ZMod q := -((2 : ZMod q) ^ 6)
  have hup : u ^ p = 1 := by
    dsimp [u]
    rw [← neg_one_mul ((2 : ZMod q) ^ 6), mul_pow, hpOdd.neg_one_pow, ← pow_mul, hroot]
    norm_num
  have hu0 : u ≠ 0 := by
    intro hz
    simp [hz, hp.ne_zero] at hup
  have hOrder := orderOf_dvd_of_pow_eq_one hup
  have hCard := ZMod.orderOf_dvd_card_sub_one hu0
  have hOne : orderOf u = 1 := by
    rcases hp.eq_one_or_self_of_dvd (orderOf u) hOrder with h | h
    · exact h
    · exact (hPeriod (h ▸ hCard)).elim
  have hu := orderOf_eq_one_iff.mp hOne
  have h65 : (65 : ZMod q) = 0 := by
    change -((2 : ZMod q) ^ 6) = 1 at hu
    have hneg := congrArg (fun a : ZMod q => -a) hu
    norm_num at hneg ⊢
    linear_combination hneg
  have hqd65 := (ZMod.natCast_eq_zero_iff 65 q).mp (by simpa using h65)
  rcases hq.dvd_mul.mp (show q ∣ 5 * 13 from hqd65) with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h))

/-- Any prime of an even binary exponent has predecessor divisible by four. -/
theorem four_dvd_predecessor_of_even_binary_supplier {k q : ℕ}
    (hk : 0 < k) (hq : q.Prime) (hqd : q ∣ 2 ^ (2 * k) + 1) : 4 ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k) + 1) 2).mpr hqd
    push_cast at hz
    simp [show (2 : ZMod 2) = 0 by decide, show 2 * k ≠ 0 by omega] at hz
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k) + 1) q).mpr hqd
  push_cast at hz
  let a := (2 : ZMod q) ^ k
  have ha2 : a ^ 2 = -1 := by
    dsimp [a]
    rw [← pow_mul, Nat.mul_comm k 2]
    exact eq_neg_of_add_eq_zero_left hz
  have ha4 : a ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, ha2]
    norm_num
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha4
  have hneg : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h
    have hCast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp hCast))
  have hNot : ¬ orderOf a ∣ 2 := fun hd =>
    hneg (ha2.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  obtain ⟨j, hj, ho⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf a ∣ 2 ^ 2 from orderOf_dvd_of_pow_eq_one ha4)
  have hj2 : j = 2 := by
    by_contra h
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with h0 | h1
    · exact hNot (ho ▸ (show 2 ^ j ∣ 2 by simp [h0]))
    · exact hNot (ho ▸ (show 2 ^ j ∣ 2 by simp [h1]))
  rw [hj2] at ho
  simpa [ho] using ZMod.orderOf_dvd_card_sub_one ha0

/-- The prime exponent index and the forced factor of four both divide q - 1. -/
theorem four_times_index_dvd_predecessor_of_binary_supplier {p q : ℕ}
    (hp : p.Prime) (hpOdd : Odd p) (hq : q.Prime)
    (hqd : q ∣ 2 ^ (6 * p) + 1) :
    q = 5 ∨ q = 13 ∨ 4 * p ∣ q - 1 := by
  rcases index_dvd_predecessor_of_binary_supplier hp hpOdd hq hqd with h | h | hd
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have hq4 := four_dvd_predecessor_of_even_binary_supplier
    (show 0 < 3*p by have := hp.pos; omega) hq
    (show q ∣ 2 ^ (2 * (3 * p)) + 1 by simpa only [show 2 * (3 * p) = 6 * p by omega] using hqd)
  have hC : Nat.Coprime 4 p := (hpOdd.coprime_two_right.pow_right 2).symm
  exact Or.inr (Or.inr (Nat.Coprime.mul_dvd_of_dvd_of_dvd hC hq4 hd))

end OMA.Erdos1052H2BinarySupplierPrimeIndex
