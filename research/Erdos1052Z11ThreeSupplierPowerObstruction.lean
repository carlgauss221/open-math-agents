import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11ThreeSupplierPowerObstruction

set_option exponentiation.threshold 4500

/-- The three recipient powers demand more than the combined supply of
the three odd successor parts and small cofactors. -/
theorem three_supplier_power_obstruction
    {w₁ w₂ w₃ j₁ j₂ j₃ c₁ c₂ s d₁ d₂ d₃ k₁ k₂ k₃ : ℕ}
    (h₁ : 2 ^ w₁ ≤ 2 ^ 10 * c₁ * k₁)
    (h₂ : 2 ^ w₂ ≤ 2 ^ 10 * c₂ * k₂)
    (h₃ : 2 ^ w₃ ≤ 2 ^ 17 * s * k₃)
    (hk₁ : k₁ = 2 * 11 ^ j₁ * d₁)
    (hk₂ : k₂ = 2 * 11 ^ j₂ * d₂)
    (hk₃ : k₃ = 2 * 11 ^ j₃ * d₃)
    (hEleven : j₁ + j₂ + j₃ ≤ 564)
    (hProd : c₁ * c₂ * s * d₁ * d₂ * d₃ ≤ 10 ^ 646)
    (hBinary : 4302 ≤ w₁ + w₂ + w₃) : False := by
  have hLower : (2 : ℕ) ^ 4302 ≤ 2 ^ (w₁ + w₂ + w₃) :=
    Nat.pow_le_pow_right (by decide) hBinary
  have hUpper : (2 : ℕ) ^ (w₁ + w₂ + w₃) ≤ 2 ^ 40 * 11 ^ 564 * 10 ^ 646 := calc
    _ = 2 ^ w₁ * 2 ^ w₂ * 2 ^ w₃ := by rw [pow_add (2 : ℕ) (w₁ + w₂) w₃, pow_add (2 : ℕ) w₁ w₂]
    _ ≤ (2 ^ 10 * c₁ * k₁) * (2 ^ 10 * c₂ * k₂) * (2 ^ 17 * s * k₃) :=
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    _ = 2 ^ 40 * 11 ^ (j₁ + j₂ + j₃) * (c₁ * c₂ * s * d₁ * d₂ * d₃) := by
      rw [hk₁, hk₂, hk₃, pow_add (11 : ℕ) (j₁ + j₂) j₃, pow_add (11 : ℕ) j₁ j₂]
      rw [show (2 : ℕ) ^ 40 = 2 ^ 10 * 2 ^ 10 * 2 ^ 17 * 2 * 2 * 2 by decide +kernel]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hEleven)) hProd
  exact (by decide +kernel : (2 : ℕ) ^ 40 * 11 ^ 564 * 10 ^ 646 < 2 ^ 4302).not_ge
    (hLower.trans hUpper)

#print axioms three_supplier_power_obstruction

end OMA.Erdos1052Z11ThreeSupplierPowerObstruction
