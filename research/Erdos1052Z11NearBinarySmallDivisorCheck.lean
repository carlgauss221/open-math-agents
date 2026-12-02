import Erdos1052Z11NearPrimeElevenPeriodicRows
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearBinarySmallDivisorCheck

open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option Elab.async false
set_option maxRecDepth 15000

/-- A checked row gives a small nontrivial divisor of the normalized binary seed. -/
def binarySmallDivisorRowCheck (row : ℕ × ℕ) : Bool :=
  let (s,q) := row
  decide (1 < q ∧ q ≤ 10 ^ 45 ∧ q.Coprime 5 ∧ powMod 4 q s + 1 = q)

theorem binary_small_divisor_of_row_check {s q : ℕ}
    (hCheck : binarySmallDivisorRowCheck (s,q) = true) (hs : Odd s) :
    1 < q ∧ q ≤ 10 ^ 45 ∧ q ∣ (2 ^ (2 * s) + 1) / 5 := by
  obtain ⟨hqLo,hqHi,hCoprime,hResidue⟩ := of_decide_eq_true hCheck
  have hPower : (2 : ℕ) ^ (2 * s) = 4 ^ s := by rw [pow_mul]; rfl
  have hDvd : q ∣ (2 : ℕ) ^ (2 * s) + 1 := by
    rw [hPower, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, ← powMod_eq,
      hResidue, Nat.mod_self]
  have hm4 : (2 * s) % 4 = 2 := by have := Nat.odd_iff.mp hs; omega
  have hFive : 5 ∣ (2 : ℕ) ^ (2 * s) + 1 :=
    (by decide : 5 ∣ (2 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index hm4 (by decide : Odd 1) (one_dvd _))
  have hProduct := Nat.mul_div_cancel' hFive
  have hqProduct : q ∣ 5 * (((2 : ℕ) ^ (2 * s) + 1) / 5) := by
    simpa only [hProduct] using hDvd
  exact ⟨hqLo,hqHi,hCoprime.dvd_of_dvd_mul_left hqProduct⟩

#print axioms binary_small_divisor_of_row_check

end OMA.Erdos1052Z11NearBinarySmallDivisorCheck
