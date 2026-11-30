import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OMA.Erdos1052Z11CoprimeBinarySeedIndices

/-- The only common prime factor of two coprime odd-index binary seeds is five. -/
theorem binary_seed_common_prime_eq_five {a b p : ℕ}
    (ha : Odd a) (_hb : Odd b) (hab : a.Coprime b) (hp : p.Prime)
    (hpa : p ∣ (2 : ℕ) ^ (2 * a) + 1) (hpb : p ∣ 2 ^ (2 * b) + 1) : p = 5 := by
  have seed_neg {x : ℕ} (hx : p ∣ (2 : ℕ) ^ (2 * x) + 1) :
      (4 : ZMod p) ^ x = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hx
    have hFour : ((2 : ℕ) : ZMod p) ^ 2 = (4 : ZMod p) := by
      rw [← Nat.cast_pow]
      rfl
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, pow_mul, hFour] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have order_dvd {x : ℕ} (hx : p ∣ (2 : ℕ) ^ (2 * x) + 1) :
      orderOf (4 : ZMod p) ∣ 2 * x := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, seed_neg hx]
    simp
  have hOrder := Nat.dvd_gcd (order_dvd hpa) (order_dvd hpb)
  rw [Nat.gcd_mul_left, hab.gcd_eq_one, Nat.mul_one] at hOrder
  have hSquare := orderOf_dvd_iff_pow_eq_one.mp hOrder
  obtain ⟨k, hk⟩ := ha
  have hNeg := seed_neg hpa
  rw [hk, pow_succ, pow_mul, hSquare, one_pow, one_mul] at hNeg
  have hFive : ((5 : ℕ) : ZMod p) = 0 := by
    rw [show 5 = (4 : ℕ) + 1 by decide, Nat.cast_add, Nat.cast_one]
    change (4 : ZMod p) + 1 = 0
    rw [hNeg, neg_add_cancel]
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp
    ((ZMod.natCast_eq_zero_iff 5 p).mp hFive)

end OMA.Erdos1052Z11CoprimeBinarySeedIndices
