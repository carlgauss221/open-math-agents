import Erdos1052Z11UniqueSource46137211
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrimeBinarySeedOrder

open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

/-- A prime above five dividing a binary seed at twice an odd prime index
is one modulo four times that index. -/
theorem four_mul_index_dvd_prime_sub_one_of_binary_seed {p s : ℕ}
    (hp : p.Prime) (hpLo : 5 < p) (hs : s.Prime) (hsOdd : Odd s)
    (hDvd : p ∣ (2 : ℕ) ^ (2 * s) + 1) : 4 * s ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hTwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hDiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hpLo.not_ge ((Nat.le_of_dvd (by decide) hDiv).trans (by decide))
  have hNeg : (2 : ZMod p) ^ (2 * s) = -1 := by
    have hZero := (ZMod.natCast_eq_zero_iff (2 ^ (2 * s) + 1) p).mpr hDvd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hZero
    exact eq_neg_of_add_eq_zero_left hZero
  have hOrder : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hTwo
  have hFourS : orderOf (2 : ZMod p) ∣ 4 * s := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * s = (2 * s) * 2 by omega, pow_mul, hNeg]
    simp
  have hsDiv : s ∣ p - 1 := by
    by_contra hsNo
    have hsOrder : ¬ s ∣ orderOf (2 : ZMod p) := fun h => hsNo (h.trans hOrder)
    have hOrder4 : orderOf (2 : ZMod p) ∣ 4 :=
      (hs.coprime_iff_not_dvd.mpr hsOrder).symm.dvd_of_dvd_mul_right hFourS
    have hPow := orderOf_dvd_iff_pow_eq_one.mp hOrder4
    have hSum : ((15 : ℕ) : ZMod p) + 1 = (2 : ZMod p) ^ 4 := by norm_num
    have hZero : ((15 : ℕ) : ZMod p) = 0 :=
      add_right_cancel ((hSum.trans hPow).trans (zero_add (1 : ZMod p)).symm)
    have hDiv : p ∣ 3 * 5 := (ZMod.natCast_eq_zero_iff 15 p).mp hZero
    rcases hp.dvd_mul.mp hDiv with h3 | h5
    · exact hpLo.not_ge ((Nat.le_of_dvd (by decide) h3).trans (by decide))
    · exact hpLo.not_ge (Nat.le_of_dvd (by decide) h5)
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpMod : p % 4 = 1 := by
    by_contra hMod
    exact no_even_seed_of_mod_four hp (by omega) (by omega : (2 * s) % 2 = 0) hDvd
  have h4 : 4 ∣ p - 1 := by omega
  have h2s : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    have hOdd := Nat.odd_iff.mp hsOdd
    omega)
  have hCoprime : Nat.Coprime 4 s := h2s.pow_left 2
  exact hCoprime.mul_dvd_of_dvd_of_dvd h4 hsDiv

#print axioms four_mul_index_dvd_prime_sub_one_of_binary_seed

end OMA.Erdos1052Z11PrimeBinarySeedOrder
