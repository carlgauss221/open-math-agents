import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11SuccessorDivides

open scoped BigOperators

/-- A successor supported on the prefix away from 2 and 11 divides the
prefix product multiplied by any upper bounds on its two prime powers. -/
theorem successor_dvd_pow_mul_prefix {D : Finset ℕ} {x a b : ℕ}
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 → q ∈ D)
    (hSquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ¬ q ^ 2 ∣ x + 1)
    (ha : padicValNat 2 (x + 1) ≤ a) (hb : padicValNat 11 (x + 1) ≤ b) :
    x + 1 ∣ 2 ^ a * 11 ^ b * ∏ q ∈ D, q := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hDvd
  by_cases hq2 : q = 2
  · subst q
    have hk := (padicValNat_dvd_iff_le_of_ne_one (by decide : (2 : ℕ) ≠ 1)
      (Nat.succ_ne_zero x)).mp hDvd
    exact (Nat.pow_dvd_pow 2 (hk.trans ha)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  by_cases hq11 : q = 11
  · subst q
    have hk := (padicValNat_dvd_iff_le_of_ne_one (by decide : (11 : ℕ) ≠ 1)
      (Nat.succ_ne_zero x)).mp hDvd
    exact (Nat.pow_dvd_pow 11 (hk.trans hb)).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hk : k ≤ 1 := by
    by_contra! hk
    exact hSquare q hq hq2 hq11 ((Nat.pow_dvd_pow q (by omega : 2 ≤ k)).trans hDvd)
  rcases k with _ | k
  · simp
  have hk0 : k = 0 := by omega
  subst k
  have hMem := hFactors q hq hq2 hq11 (by simpa using hDvd)
  simpa using dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hMem) (2 ^ a * 11 ^ b)

private theorem weight_le_of_size {x p k : ℕ} (hp : 1 < p) (hSize : x + 1 < p ^ (k + 1)) :
    padicValNat p (x + 1) ≤ k := by
  by_contra! hTooLarge
  have hDvd : p ^ (k + 1) ∣ x + 1 :=
    (padicValNat_dvd_iff_le_of_ne_one (by omega) (Nat.succ_ne_zero x)).mpr hTooLarge
  exact hSize.not_ge (Nat.le_of_dvd (Nat.succ_pos x) hDvd)

/-- Size bounds provide fixed exponents for an integer modulus test. -/
theorem successor_dvd_pow_mul_prefix_of_size {D : Finset ℕ} {x a b : ℕ}
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 → q ∈ D)
    (hSquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ¬ q ^ 2 ∣ x + 1)
    (hTwo : x + 1 < 2 ^ (a + 1)) (hEleven : x + 1 < 11 ^ (b + 1)) :
    x + 1 ∣ 2 ^ a * 11 ^ b * ∏ q ∈ D, q :=
  successor_dvd_pow_mul_prefix hFactors hSquare (weight_le_of_size (by decide) hTwo)
    (weight_le_of_size (by decide) hEleven)

/-- Removing the two exact prime powers leaves a divisor of the prefix product. -/
theorem stripped_successor_dvd_prefix {D : Finset ℕ} {x : ℕ}
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ x + 1 → q ∈ D)
    (hSquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ¬ q ^ 2 ∣ x + 1) :
    (x + 1) / (2 ^ padicValNat 2 (x + 1) * 11 ^ padicValNat 11 (x + 1)) ∣ ∏ q ∈ D, q := by
  let K := 2 ^ padicValNat 2 (x + 1) * 11 ^ padicValNat 11 (x + 1)
  have hKPos : 0 < K := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hKDvd : K ∣ x + 1 :=
    (((by decide : Nat.Coprime 2 11).pow _ _).mul_dvd_of_dvd_of_dvd
      pow_padicValNat_dvd pow_padicValNat_dvd)
  change (x + 1) / K ∣ _
  apply (Nat.mul_dvd_mul_iff_left hKPos).mp
  rw [Nat.mul_div_cancel' hKDvd]
  exact successor_dvd_pow_mul_prefix hFactors hSquare le_rfl le_rfl

#print axioms successor_dvd_pow_mul_prefix
#print axioms successor_dvd_pow_mul_prefix_of_size
#print axioms stripped_successor_dvd_prefix

end OMA.Erdos1052Z11SuccessorDivides
