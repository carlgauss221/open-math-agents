import Erdos1052Z11NearPrimeElevenPeriodicRows
import Erdos1052OddIndexPowerDivisibility
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearElevenSmallDivisorCheck

open private powMod powMod_eq from Erdos1052Z11NearPrimeElevenPeriodicRows
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000

/-- A checked row gives a small nontrivial divisor of the normalized eleven seed. -/
def elevenSmallDivisorRowCheck (row : ℕ × ℕ) : Bool :=
  let (t,q) := row
  decide (1 < q ∧ q ≤ 10 ^ 45 ∧ q.Coprime 122 ∧ powMod 121 q t + 1 = q)

theorem eleven_small_divisor_of_row_check {t q : ℕ}
    (hCheck : elevenSmallDivisorRowCheck (t,q) = true) (ht : Odd t) :
    1 < q ∧ q ≤ 10 ^ 45 ∧ q ∣ (1 + 11 ^ (2 * t)) / 122 := by
  obtain ⟨hqLo,hqHi,hCoprime,hResidue⟩ := of_decide_eq_true hCheck
  have hPower : (11 : ℕ) ^ (2 * t) = 121 ^ t := by rw [pow_mul]; rfl
  have hDvd : q ∣ 1 + (11 : ℕ) ^ (2 * t) := by
    rw [Nat.add_comm 1, hPower, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, ← powMod_eq,
      hResidue, Nat.mod_self]
  have he4 : (2 * t) % 4 = 2 := by have := Nat.odd_iff.mp ht; omega
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ (2 * t) := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  have hProduct := Nat.mul_div_cancel' h122
  have hqProduct : q ∣ 122 * ((1 + (11 : ℕ) ^ (2 * t)) / 122) := by simpa only [hProduct] using hDvd
  exact ⟨hqLo,hqHi,hCoprime.dvd_of_dvd_mul_left hqProduct⟩

#print axioms eleven_small_divisor_of_row_check

end OMA.Erdos1052Z11NearElevenSmallDivisorCheck
