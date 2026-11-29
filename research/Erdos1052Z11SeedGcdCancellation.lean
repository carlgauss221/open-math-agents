import Mathlib.Data.Nat.Prime.Defs

namespace OMA.Erdos1052Z11SeedGcdCancellation

/-- Removing the common factors with `A` leaves a divisor of the other factor. -/
theorem div_gcd_dvd_of_dvd_mul {a A u : ℕ} (ha : 0 < a) (h : a ∣ A * u) :
    a / Nat.gcd a A ∣ u := by
  let g := Nat.gcd a A
  have hg : 0 < g := Nat.gcd_pos_of_pos_left A ha
  have haSplit : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a A)
  have hASplit : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_right a A)
  have hReduced : a / g ∣ (A / g) * u := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [haSplit, ← Nat.mul_assoc, hASplit]
  exact (Nat.coprime_div_gcd_div_gcd (m := a) (n := A) hg).dvd_of_dvd_mul_left hReduced

/-- A nontrivial quotient after cancellation must be the remaining prime. -/
theorem div_gcd_eq_prime_of_dvd_mul {a A u : ℕ} (ha : 0 < a) (h : a ∣ A * u)
    (hu : u.Prime) (hResidual : 1 < a / Nat.gcd a A) : a / Nat.gcd a A = u :=
  (Nat.dvd_prime_two_le hu hResidual).mp (div_gcd_dvd_of_dvd_mul ha h)

theorem prime_div_gcd_of_dvd_mul {a A u : ℕ} (ha : 0 < a) (h : a ∣ A * u)
    (hu : u.Prime) (hResidual : 1 < a / Nat.gcd a A) : (a / Nat.gcd a A).Prime := by
  rw [div_gcd_eq_prime_of_dvd_mul ha h hu hResidual]
  exact hu

end OMA.Erdos1052Z11SeedGcdCancellation
