import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.Erdos1052OddIndexPowerDivisibility

/-- An odd divisor of an exponent congruent to two modulo four gives a divisor
at its doubled index for every natural base. -/
theorem pow_add_one_dvd_of_odd_index {a e j : ℕ}
    (he4 : e % 4 = 2) (hj : Odd j) (hjDvd : j ∣ e) :
    a ^ (2 * j) + 1 ∣ a ^ e + 1 := by
  obtain ⟨k, hk⟩ := hj.coprime_two_left.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ e) hjDvd
  have hkOdd : Odd k := by
    apply Nat.odd_iff.mpr
    by_contra hkOne
    obtain ⟨r, rfl⟩ : 2 ∣ k := by omega
    have hFour : 4 ∣ e := ⟨j * r, by
      rw [hk]
      change (2 * j) * (2 * r) = (2 * 2) * (j * r)
      ac_rfl⟩
    omega
  have hPower : a ^ e = (a ^ (2 * j)) ^ k := by
    rw [hk, pow_mul]
  rw [hPower]
  simpa only [one_pow] using hkOdd.nat_add_dvd_pow_add_pow (a ^ (2 * j)) 1

#print axioms pow_add_one_dvd_of_odd_index

end OMA.Erdos1052OddIndexPowerDivisibility
