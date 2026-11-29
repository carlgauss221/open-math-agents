import Erdos1052H2ThreeDivisibilityIndex18432
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinarySmallFactors

open OMA.Erdos1052H2ThreeDivisibilityIndex18432 (valuation_choices_below_110592_of_three_dvd)
open private squarePower squarePower_modEq from Erdos1052PrimeIndexCertificates

/-- The binary term contains exactly one factor of five and of thirteen at each candidate index. -/
theorem factors_at_index {p : ℕ} (hp : p = 12979 ∨ p = 13873 ∨ p = 17827) :
    (65 ∣ 2 ^ (6 * p) + 1) ∧ (¬ 25 ∣ 2 ^ (6 * p) + 1) ∧ ¬ 169 ∣ 2 ^ (6 * p) + 1 := by
  have hBound : 3 * p < 2 ^ 16 := by rcases hp with rfl | rfl | rfl <;> decide
  have hEq : (2 : ℕ) ^ (6 * p) = 4 ^ (3 * p) := by
    rw [show 6 * p = 2 * (3 * p) by omega, pow_mul]
    rfl
  have check (q : ℕ) : q ∣ 2 ^ (6*p) + 1 ↔ (squarePower q 4 16 (3*p) + 1) % q = 0 := by
    rw [hEq, ← Nat.modEq_zero_iff_dvd]
    have hMod : (squarePower q 4 16 (3*p) + 1) % q = (4 ^ (3*p) + 1) % q :=
      (squarePower_modEq q 4 16 (3*p) hBound).add_right 1
    change (4 ^ (3*p) + 1) % q = 0 % q ↔ (squarePower q 4 16 (3*p) + 1) % q = 0
    rw [Nat.zero_mod, hMod]
  constructor
  · apply (check 65).mpr
    rcases hp with rfl | rfl | rfl <;> decide
  · constructor
    · intro h
      have hEq := (check 25).mp h
      exact (by rcases hp with rfl | rfl | rfl <;> decide : (squarePower 25 4 16 (3*p)+1)%25≠0) hEq
    · intro h
      have hEq := (check 169).mp h
      exact (by rcases hp with rfl | rfl | rfl <;> decide : (squarePower 169 4 16 (3*p)+1)%169≠0) hEq

/-- The factors of five and thirteen are both simple in the binary term
throughout the certified three-divisible window. -/
theorem five_and_thirteen_simple_of_three_dvd_lt_110592 {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 110592) :
    let B : ℕ := 2 ^ padicValNat 2 n + 1
    65 ∣ B ∧ (¬ 25 ∣ B) ∧ ¬ 169 ∣ B := by
  dsimp only
  rcases valuation_choices_below_110592_of_three_dvd h hZ hS h4 hm h3 hlt with he | he | he
  · have hi : padicValNat 2 n = 6 * 12979 := he
    rw [hi]
    exact factors_at_index (Or.inl rfl)
  · have hi : padicValNat 2 n = 6 * 13873 := he
    rw [hi]
    exact factors_at_index (Or.inr (Or.inl rfl))
  · have hi : padicValNat 2 n = 6 * 17827 := he
    rw [hi]
    exact factors_at_index (Or.inr (Or.inr rfl))

end OMA.Erdos1052H2BinarySmallFactors
