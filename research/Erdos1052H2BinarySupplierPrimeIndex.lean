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

end OMA.Erdos1052H2BinarySupplierPrimeIndex
