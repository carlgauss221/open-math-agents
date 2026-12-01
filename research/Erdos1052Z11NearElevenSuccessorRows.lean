import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity

namespace OMA.Erdos1052Z11NearElevenSuccessorRows

/-- Check the size, parity, and congruence of a proposed factor of the successor. -/
def elevenSuccessorRowCheck (t r : ℕ) : Bool :=
  decide (r < 907039141 ∧ r % 2 = 1 ∧ r ≠ 11) &&
    decide (((11 : ℕ) ^ (2 * t) + 123) % (122 * r) = 0)

/-- Each checked row gives an odd divisor of the normalized eleven seed's successor. -/
theorem eleven_successor_row_sound {t r : ℕ}
    (hCheck : elevenSuccessorRowCheck t r = true) :
    Odd r ∧ r ≠ 11 ∧ r < 907039141 ∧ r ∣ ((1 + 11 ^ (2 * t)) / 122) + 1 := by
  obtain ⟨hValid, hResidue⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨hCap, hOdd, hEleven⟩ := of_decide_eq_true hValid
  have hDvd : 122 * r ∣ (1 + 11 ^ (2 * t)) + 122 := by
    rw [show (1 + 11 ^ (2 * t) : ℕ) + 122 = 11 ^ (2 * t) + 123 by omega]
    exact Nat.dvd_iff_mod_eq_zero.mpr (of_decide_eq_true hResidue)
  obtain ⟨k, hProduct⟩ := hDvd
  have hQuotient := congrArg (fun n : ℕ => n / 122) hProduct
  have hPos : 0 < (122 : ℕ) := by decide
  rw [Nat.add_div_right _ hPos, Nat.mul_assoc, Nat.mul_div_cancel_left _ hPos] at hQuotient
  exact ⟨Nat.odd_iff.mpr hOdd, hEleven, hCap, k, hQuotient⟩

#print axioms eleven_successor_row_sound

end OMA.Erdos1052Z11NearElevenSuccessorRows
