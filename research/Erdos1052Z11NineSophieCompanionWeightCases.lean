import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace OMA.Erdos1052Z11NineSophieCompanionWeightCases

set_option Elab.async false
set_option exponentiation.threshold 2000

private theorem eleven_power_dvd_scaled {e : ℕ} (he : 499 ≤ e) (a d : ℕ) :
    (11 : ℕ) ^ 499 ∣ a * 11 ^ e * d :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 11 he) a) d

private theorem correction_bound :
    (5 : ℕ) * (1 + 2 * 11 ^ 3 * 10 ^ 508) < 10 ^ 513 := by decide +kernel

/-- Above total eleven weight 501 the companion has high weight, and the child has low weight. -/
theorem sophie_companion_weight_cases {R c p q t j k l b D F J : ℕ}
    (hR : R = c * p * q) (hc : c = 1 ∨ c = 5) (hLow : j ≤ 3 ∨ k ≤ 3)
    (hD : 0 < D) (hF : 0 < F) (hJ : 0 < J) (hBudget : D * F * J ≤ 10 ^ 508)
    (hp : p + 1 = 2 * 11 ^ j * D * t) (hq : q + 1 = 2 * 11 ^ k * F)
    (ht : t + 1 = 2 ^ b * 11 ^ l * J)
    (hResidueLo : 10 ^ 513 ≤ R % 11 ^ 499)
    (hResidueHi : R % 11 ^ 499 + 10 ^ 513 < 11 ^ 499) :
    j + k ≤ 501 ∨ (j ≤ 3 ∧ 499 ≤ k ∧ l ≤ 498) := by
  by_cases hTotal : j + k ≤ 501
  · exact Or.inl hTotal
  right
  let M : ℕ := 11 ^ 499
  change 10 ^ 513 ≤ R % M at hResidueLo
  change R % M + 10 ^ 513 < M at hResidueHi
  have hcLe : c ≤ 5 := by omega
  have hPair : D * F ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hJ).trans hBudget
  have hDLe : D ≤ 10 ^ 508 := (Nat.le_mul_of_pos_right _ hF).trans hPair
  have hFLe : F ≤ 10 ^ 508 := (Nat.le_mul_of_pos_left _ hD).trans hPair
  rcases hLow with hj | hk
  · have hkHigh : 499 ≤ k := by omega
    refine ⟨hj, hkHigh, ?_⟩
    by_contra hChild
    have hlHigh : 499 ≤ l := by omega
    have hqDiv : M ∣ q + 1 := by
      rw [hq]
      exact eleven_power_dvd_scaled hkHigh 2 F
    have htDiv : M ∣ t + 1 := by
      rw [ht]
      exact eleven_power_dvd_scaled hlHigh (2 ^ b) J
    let A := 2 * 11 ^ j * D
    have hA : A ≤ 2 * 11 ^ 3 * 10 ^ 508 := by
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hj)) hDLe
    have hCorrection : c * (1 + A) < 10 ^ 513 :=
      (Nat.mul_le_mul hcLe (Nat.add_le_add_left hA 1)).trans_lt correction_bound
    have hpEq : p + 1 = A * t := hp
    have hpPadded : p + (1 + A) = A * (t + 1) := by
      rw [← Nat.add_assoc, hpEq, Nat.mul_add, Nat.mul_one]
    have hEq : R + c * (1 + A) * (q + 1) = c * q * (A * (t + 1)) + c * (1 + A) := by
      rw [hR, ← hpPadded]
      ring
    have hMulQ : M ∣ c * (1 + A) * (q + 1) := dvd_mul_of_dvd_right hqDiv _
    have hMulT : M ∣ c * q * (A * (t + 1)) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right htDiv _) _
    have hMod : R % M = (c * (1 + A)) % M := calc
      _ = (R + c * (1 + A) * (q + 1)) % M := by
        rw [Nat.add_mod R _ M, Nat.mod_eq_zero_of_dvd hMulQ, Nat.add_zero, Nat.mod_mod]
      _ = (c * q * (A * (t + 1)) + c * (1 + A)) % M := congrArg (fun s => s % M) hEq
      _ = _ := by
        rw [Nat.add_mod _ (c * (1 + A)) M, Nat.mod_eq_zero_of_dvd hMulT, Nat.zero_add, Nat.mod_mod]
    exact hResidueLo.not_gt ((hMod.le.trans (Nat.mod_le _ _)).trans_lt hCorrection)
  · exfalso
    have hjHigh : 499 ≤ j := by omega
    have hpDiv : M ∣ p + 1 := by
      rw [hp]
      exact dvd_mul_of_dvd_left (eleven_power_dvd_scaled hjHigh 2 D) t
    have hqLe : q ≤ 2 * 11 ^ 3 * 10 ^ 508 := calc
      _ ≤ q + 1 := Nat.le_succ _
      _ = 2 * 11 ^ k * F := hq
      _ ≤ _ := Nat.mul_le_mul
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) hk)) hFLe
    have hCorrection : c * q < 10 ^ 513 :=
      (Nat.mul_le_mul hcLe (hqLe.trans (Nat.le_add_left _ _))).trans_lt correction_bound
    have hSumMod : R % M + c * q < M :=
      (Nat.add_lt_add_left hCorrection (R % M)).trans hResidueHi
    have hCorrectionMod : c * q < M := (Nat.le_add_left _ _).trans_lt hSumMod
    have hEq : R + c * q = (p + 1) * (c * q) := by
      rw [hR]
      ring
    have hMultiple : M ∣ R + c * q := by
      rw [hEq]
      exact dvd_mul_of_dvd_left hpDiv _
    have hZero := Nat.mod_eq_zero_of_dvd hMultiple
    rw [Nat.add_mod R (c * q) M, Nat.mod_eq_of_lt hCorrectionMod,
      Nat.mod_eq_of_lt hSumMod] at hZero
    omega

#print axioms sophie_companion_weight_cases

end OMA.Erdos1052Z11NineSophieCompanionWeightCases
