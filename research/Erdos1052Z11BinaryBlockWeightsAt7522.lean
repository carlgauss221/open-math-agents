import Erdos1052Z11EarlyBinaryBlockWeights
import Batteries.Tactic.OpenPrivate

/-! Eleven-adic successor bounds for the normalized binary blocks at 7522. -/

namespace OMA.Erdos1052Z11BinaryBlockWeightsAt7522

open private single_factor_weight_lt two_factor_weights_le from Erdos1052Z11EarlyBinaryBlockWeights

set_option exponentiation.threshold 8000

def binary7522Minus : ℕ := 2 ^ 3761 - 2 ^ 1881 + 1

def binary7522Plus : ℕ := (2 ^ 3761 + 2 ^ 1881 + 1) / 5

/-- The weight cap for the core and three large binary factors at 7522. -/
def binary7522WeightCap : ℕ → ℕ
  | 1 => 1211
  | 2 => 1254
  | 3 => 1297
  | 4 => 1340
  | 5 => 1383
  | _ => 0

private def singleFactorExponent (l : ℕ) : ℕ :=
  match l with
  | 1 => 45
  | 2 => 88
  | 3 => 131
  | 4 => 174
  | 5 => 217
  | _ => 0

private theorem block_checks {l a b : ℕ} (hlLo : 1 ≤ l) (hlHi : l ≤ 5)
    (hOrientation : (a = binary7522Minus ∧ b = binary7522Plus) ∨
      (a = binary7522Plus ∧ b = binary7522Minus)) :
    0 < a % 11 ^ singleFactorExponent l ∧
      a % 11 ^ singleFactorExponent l + 10 ^ (45 * l) < 11 ^ singleFactorExponent l ∧
      4 * b < 11 ^ 1088 ∧ 80 + (singleFactorExponent l - 1) + 1087 ≤ binary7522WeightCap l := by
  rcases hOrientation with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases l <;> decide +kernel

/-- A block with one large factor and a block with two large factors bound
the three large binary successor weights when the binary exponent is 7522. -/
theorem binary_7522_block_weights_le {l a b p q r s t : ℕ}
    (hlLo : 1 ≤ l) (hlHi : l ≤ 5)
    (hOrientation : (a = binary7522Minus ∧ b = binary7522Plus) ∨
      (a = binary7522Plus ∧ b = binary7522Minus))
    (ha : a = p * s) (hb : b = q * r * t) (hs : s ≤ 10 ^ (45 * l)) (ht : 0 < t)
    (hq : 10 ^ 45 < q) (hr : 10 ^ 45 < r) :
    80 + padicValNat 11 (p + 1) + padicValNat 11 (q + 1) + padicValNat 11 (r + 1) ≤
      binary7522WeightCap l := by
  obtain ⟨hPos, hGap, hSize, hCap⟩ := block_checks hlLo hlHi hOrientation
  have hp := single_factor_weight_lt ha hs hPos hGap
  have hPair := two_factor_weights_le (u := 1087) hb
    (Nat.zero_lt_of_lt hq) (Nat.zero_lt_of_lt hr) ht hSize
  omega

#print axioms binary_7522_block_weights_le

end OMA.Erdos1052Z11BinaryBlockWeightsAt7522
