import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11DirectPairSeedBudget

private theorem binary_power_le_of_seed_scale {e budget w v : ℕ}
    (hScaled : 2 ^ w * 11 ^ v ≤ 11 ^ e) (hBudget : e ≤ budget + v) :
    2 ^ w ≤ 11 ^ budget := by
  have hOrder : 11 ^ e ≤ 11 ^ v * 11 ^ budget := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide) : 0 < (11 : ℕ) ^ e)
  calc
    2 ^ w * 11 ^ e ≤ 2 ^ w * (11 ^ v * 11 ^ budget) := Nat.mul_le_mul_left _ hOrder
    _ = (2 ^ w * 11 ^ v) * 11 ^ budget := by rw [Nat.mul_assoc]
    _ ≤ 11 ^ e * 11 ^ budget := Nat.mul_le_mul_right _ hScaled
    _ = 11 ^ budget * 11 ^ e := Nat.mul_comm _ _

/-- If both exterior primes have direct eleven-seed suppliers, the powers of
eleven in both suppliers and both exteriors cancel against the seed exponent.
A singleton supplier set is included by taking the second supplier and its
assigned product to be one. -/
theorem two_direct_successors_binary_power_le {e budget w₁ w₂ v₁ v₂ a b r₁ r₂ y z s c d : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hy : 0 < y) (hz : 0 < z) (hs : 0 < s)
    (hFirst : 2 ^ w₁ * 11 ^ v₁ ∣ r₁ + 1) (hSecond : 2 ^ w₂ * 11 ^ v₂ ∣ r₂ + 1)
    (hAssigned : r₁ * r₂ = c * d)
    (hY : 11 ^ a * c ∣ y + 1) (hZ : 11 ^ b * d ∣ z + 1)
    (hSeed : 122 * (y * z * s) = 1 + 11 ^ e)
    (hBudget : e ≤ budget + (v₁ + v₂ + a + b)) :
    2 ^ (w₁ + w₂) ≤ 11 ^ budget := by
  have hFirstLe := Nat.le_of_dvd (Nat.succ_pos r₁) hFirst
  have hSecondLe := Nat.le_of_dvd (Nat.succ_pos r₂) hSecond
  have hYLe := Nat.le_of_dvd (Nat.succ_pos y) hY
  have hZLe := Nat.le_of_dvd (Nat.succ_pos z) hZ
  have hYZ : y * z ≤ y * z * s := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (y * z) (show 1 ≤ s by omega)
  have hPositive : 0 < y * z * s := Nat.mul_pos (Nat.mul_pos hy hz) hs
  have hScaled : 2 ^ (w₁ + w₂) * 11 ^ (v₁ + v₂ + a + b) ≤ 11 ^ e := by
    calc
      2 ^ (w₁ + w₂) * 11 ^ (v₁ + v₂ + a + b) =
          ((2 ^ w₁ * 11 ^ v₁) * (2 ^ w₂ * 11 ^ v₂)) * 11 ^ (a + b) := by
            simp only [pow_add]
            ac_rfl
      _ ≤ ((r₁ + 1) * (r₂ + 1)) * 11 ^ (a + b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hFirstLe hSecondLe)
      _ ≤ ((2 * r₁) * (2 * r₂)) * 11 ^ (a + b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * (r₁ * r₂) * 11 ^ (a + b) := by ring
      _ = 4 * ((11 ^ a * c) * (11 ^ b * d)) := by
        rw [hAssigned, pow_add]
        ac_rfl
      _ ≤ 4 * ((y + 1) * (z + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hYLe hZLe)
      _ ≤ 4 * ((2 * y) * (2 * z)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 16 * (y * z) := by ring
      _ ≤ 16 * (y * z * s) := Nat.mul_le_mul_left _ hYZ
      _ ≤ 11 ^ e := by omega
  exact binary_power_le_of_seed_scale hScaled hBudget

#print axioms two_direct_successors_binary_power_le

/-- The same budget bound applies in a chain with one large eleven supplier
and two exterior primes in succession. -/
theorem two_successors_in_chain_binary_power_le {e budget w₁ w₂ v₁ v₂ a r₁ r₂ y s : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hy : 0 < y) (hs : 0 < s)
    (hFirst : 2 ^ w₁ * 11 ^ v₁ ∣ r₁ + 1)
    (hSecond : (2 ^ w₂ * 11 ^ v₂) * r₁ ∣ r₂ + 1)
    (hY : 11 ^ a * r₂ ∣ y + 1)
    (hSeed : 122 * (y * s) = 1 + 11 ^ e) (hBudget : e ≤ budget + (v₁ + v₂ + a)) :
    2 ^ (w₁ + w₂) ≤ 11 ^ budget := by
  have hFirstLe := (Nat.le_of_dvd (Nat.succ_pos r₁) hFirst).trans (show r₁ + 1 ≤ 2 * r₁ by omega)
  have hSecondLe := Nat.le_of_dvd (Nat.succ_pos r₂) hSecond
  have hYLe := Nat.le_of_dvd (Nat.succ_pos y) hY
  have hyS : y ≤ y * s := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left y (show 1 ≤ s by omega)
  have hsPositive : 0 < y * s := Nat.mul_pos hy hs
  apply binary_power_le_of_seed_scale (v := v₁ + v₂ + a) _ hBudget
  calc
    2 ^ (w₁ + w₂) * 11 ^ (v₁ + v₂ + a) =
        ((2 ^ w₁ * 11 ^ v₁) * (2 ^ w₂ * 11 ^ v₂)) * 11 ^ a := by
          simp only [pow_add]
          ac_rfl
    _ ≤ ((2 * r₁) * (2 ^ w₂ * 11 ^ v₂)) * 11 ^ a :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFirstLe)
    _ = 2 * (((2 ^ w₂ * 11 ^ v₂) * r₁) * 11 ^ a) := by ac_rfl
    _ ≤ 2 * ((r₂ + 1) * 11 ^ a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hSecondLe)
    _ ≤ 2 * ((2 * r₂) * 11 ^ a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 4 * (11 ^ a * r₂) := by ring
    _ ≤ 4 * (y + 1) := Nat.mul_le_mul_left _ hYLe
    _ ≤ 8 * y := by omega
    _ ≤ 8 * (y * s) := Nat.mul_le_mul_left _ hyS
    _ ≤ 11 ^ e := by omega

#print axioms two_successors_in_chain_binary_power_le

end OMA.Erdos1052Z11DirectPairSeedBudget
