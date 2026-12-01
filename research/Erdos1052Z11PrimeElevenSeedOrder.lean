import Erdos1052Z11UniqueSource46137211
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrimeElevenSeedOrder

open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

/-- A prime above 61 dividing the eleven seed at twice an odd prime index
is one modulo four times that index. -/
theorem four_mul_index_dvd_prime_sub_one_of_eleven_seed {p s : ℕ}
    (hp : p.Prime) (hpLo : 61 < p) (hs : s.Prime) (hsOdd : Odd s)
    (hSeed : p ∣ 1 + 11 ^ (2 * s)) : 4 * s ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hRaw : p ∣ (11 : ℕ) ^ (2 * s) + 1 := by simpa only [Nat.add_comm] using hSeed
  have hEleven : (11 : ZMod p) ≠ 0 := by
    intro hZero
    have hDiv : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp hZero
    exact hpLo.not_ge ((Nat.le_of_dvd (by decide) hDiv).trans (by decide))
  have hNeg : (11 : ZMod p) ^ (2 * s) = -1 := by
    have hZero := (ZMod.natCast_eq_zero_iff (11 ^ (2 * s) + 1) p).mpr hRaw
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at hZero
    exact eq_neg_of_add_eq_zero_left hZero
  have hOrder : orderOf (11 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hEleven
  have hFourS : orderOf (11 : ZMod p) ∣ 4 * s := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 4 * s = (2 * s) * 2 by omega, pow_mul, hNeg]
    simp
  have hsDiv : s ∣ p - 1 := by
    by_contra hsNo
    have hsOrder : ¬ s ∣ orderOf (11 : ZMod p) := fun h => hsNo (h.trans hOrder)
    have hOrder4 : orderOf (11 : ZMod p) ∣ 4 :=
      (hs.coprime_iff_not_dvd.mpr hsOrder).symm.dvd_of_dvd_mul_right hFourS
    have hPow4 := orderOf_dvd_iff_pow_eq_one.mp hOrder4
    obtain ⟨k, hk⟩ := hsOdd
    have hPow2 : (11 : ZMod p) ^ (2 * s) = (11 : ZMod p) ^ 2 := by
      rw [show 2 * s = 4 * k + 2 by omega, pow_add, pow_mul, hPow4, one_pow, one_mul]
    have hSquare : (11 : ZMod p) ^ 2 = -1 := hPow2.symm.trans hNeg
    have hSum : ((122 : ℕ) : ZMod p) = (11 : ZMod p) ^ 2 + 1 := by norm_num
    have hZero : ((122 : ℕ) : ZMod p) = 0 := by rw [hSum, hSquare, neg_add_cancel]
    have hDiv : p ∣ 2 * 61 := (ZMod.natCast_eq_zero_iff 122 p).mp hZero
    rcases hp.dvd_mul.mp hDiv with h2 | h61
    · exact hpLo.not_ge ((Nat.le_of_dvd (by decide) h2).trans (by decide))
    · exact hpLo.not_ge (Nat.le_of_dvd (by decide) h61)
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpMod : p % 4 = 1 := by
    by_contra hMod
    exact no_even_seed_of_mod_four hp (by omega) (by omega : (2 * s) % 2 = 0) hRaw
  have h4 : 4 ∣ p - 1 := by omega
  have h2s : Nat.Coprime 2 s := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    have hOdd := Nat.odd_iff.mp hsOdd
    omega)
  exact (h2s.pow_left 2 : Nat.Coprime 4 s).mul_dvd_of_dvd_of_dvd h4 hsDiv

#print axioms four_mul_index_dvd_prime_sub_one_of_eleven_seed

end OMA.Erdos1052Z11PrimeElevenSeedOrder
