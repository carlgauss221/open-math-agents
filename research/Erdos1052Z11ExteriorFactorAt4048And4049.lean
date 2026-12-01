import Erdos1052Z11LowWeightNonseedCandidatesAt2362

namespace OMA.Erdos1052Z11ExteriorFactorAt4048And4049

set_option exponentiation.threshold 8000

/-- In the two valuation cases the single exterior factor fixes the odd
part up to a multiplier of eleven, by size and the residues modulo three. -/
theorem single_exterior_factor_at_4048_and_4049 {r w q j d : ℕ}
    (hw : w = 4048 ∨ w = 4049) (hrPow : r + 1 = 2 ^ w * q)
    (hrMod : r % 3 = 1) (hdMod : d % 3 = 1)
    (hdLo : 25364273089539473407 ≤ d) (hq : q = 11 ^ j * d)
    (h48 : w = 4048 → q ≤ 1549184843701463617711)
    (h49 : w = 4049 → q ≤ 241167077249648952964) :
    d ≤ 241167077249648952964 ∧
      ((w = 4048 ∧ q = 11 * d) ∨ (w = 4049 ∧ q = d)) := by
  have hProd (i : ℕ) (hi : i ≤ j) : (11 : ℕ) ^ i * 25364273089539473407 ≤ q := by
    rw [hq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) hdLo
  rcases hw with hw | hw
  · have hQ := h48 hw
    have hjHi : j ≤ 1 := by
      by_contra! hj
      exact (by decide : 1549184843701463617711 < (11 : ℕ) ^ 2 * 25364273089539473407).not_ge
        ((hProd 2 (by omega)).trans hQ)
    have hjEq : j = 1 := by
      by_contra! hBad
      have hj0 : j = 0 := by omega
      have hqEq : q = d := by simpa only [hj0, pow_zero, Nat.one_mul] using hq
      have hTwo : (2 : ℕ) ^ w % 3 = 1 := by rw [hw]; decide +kernel
      have hMod := congrArg (fun a : ℕ => a % 3) hrPow
      change (r + 1) % 3 = (2 ^ w * q) % 3 at hMod
      rw [Nat.mul_mod, hTwo, Nat.one_mul, Nat.mod_mod, hqEq, hdMod] at hMod
      omega
    have hqEq : q = 11 * d := by simpa only [hjEq, pow_one] using hq
    exact ⟨by omega, Or.inl ⟨hw, hqEq⟩⟩
  · have hQ := h49 hw
    have hjEq : j = 0 := by
      by_contra! hj
      exact (by decide : 241167077249648952964 < (11 : ℕ) ^ 1 * 25364273089539473407).not_ge
        ((hProd 1 (by omega)).trans hQ)
    have hqEq : q = d := by simpa only [hjEq, pow_zero, Nat.one_mul] using hq
    exact ⟨hqEq ▸ hQ, Or.inr ⟨hw, hqEq⟩⟩

#print axioms single_exterior_factor_at_4048_and_4049

end OMA.Erdos1052Z11ExteriorFactorAt4048And4049
