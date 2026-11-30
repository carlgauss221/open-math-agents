import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11BinarySuccessorCofactor

set_option exponentiation.threshold 806 in
/-- The divisibility exclusions give a lower bound on the cofactor in terms
of the successor's eleven-adic valuation. -/
theorem binary_seed_weight_cofactor_bound {F p d c : ℕ}
    (hd : 0 < d) (hdHi : d ≤ 10 ^ 806) (hcPos : 0 < c) (hcHi : c ≤ 5)
    (hEq : F = p * (c * d))
    (hGrid : ∀ j, 1 ≤ j → j ≤ 100 → c * d ≤ 5 * 11 ^ (8 * (j - 1)) →
      ¬ 11 ^ (8 * j) ∣ F + c * d) :
    ∃ g, 11 ^ g ≤ d ∧ padicValNat 11 (p + 1) ≤ g + 15 := by
  let v := padicValNat 11 (p + 1)
  have hDiv {j : ℕ} (hj : 8 * j ≤ v) : (11 : ℕ) ^ (8 * j) ∣ F + c * d := by
    have hSucc :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : 11 ≠ 1) (Nat.succ_ne_zero p)).2 hj
    have hFactor : (p + 1) * (c * d) = F + c * d := by
      rw [hEq, Nat.add_mul, Nat.one_mul]
    exact hFactor ▸ dvd_mul_of_dvd_left hSucc (c * d)
  have hvHi : v < 800 := by
    by_contra! hv
    have hCut : d ≤ (11 : ℕ) ^ (8 * (100 - 1)) := hdHi.trans (by decide +kernel)
    exact hGrid 100 (by decide) (by decide) (Nat.mul_le_mul hcHi hCut) (hDiv (j := 100) hv)
  by_cases hvSmall : v < 8
  · refine ⟨0, ?_, ?_⟩
    · change 1 ≤ d
      exact Nat.pos_of_mul_pos_left (Nat.mul_pos hcPos hd)
    · change v ≤ 0 + 15
      omega
  let j := v / 8
  let g := 8 * (j - 1)
  have hjLo : 1 ≤ j := by dsimp only [j]; omega
  have hjHi : j ≤ 100 := by dsimp only [j]; omega
  have hjWeight : 8 * j ≤ v := by dsimp only [j]; omega
  have hdLo : (11 : ℕ) ^ g ≤ d := by
    by_contra! hdSmall
    exact hGrid j hjLo hjHi (Nat.mul_le_mul hcHi hdSmall.le) (hDiv hjWeight)
  refine ⟨g, hdLo, ?_⟩
  change v ≤ g + 15
  dsimp only [g, j]
  omega

end OMA.Erdos1052Z11BinarySuccessorCofactor
