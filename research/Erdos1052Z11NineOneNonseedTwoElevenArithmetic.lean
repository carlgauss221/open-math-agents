import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineOneNonseedTwoElevenArithmetic

set_option Elab.async false
set_option exponentiation.threshold 3800

/-- The other eleven factor has large successor weight, and the supplier of
the nonseed contributes exactly two factors of eleven to its successor. -/
theorem two_eleven_supplier_weights_of_upper_gap {e r y z A D j k : ℕ}
    (hA : 0 < A) (hCap : A * D ≤ 10 ^ 508)
    (hj : j ≤ e) (hk : k ≤ e)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r)
    (hz : z + 1 = 2 * 11 ^ k * D)
    (hr : (2 : ℕ) ^ 3500 ∣ r + 1)
    (hGap : (11 : ℕ) ^ e % 2 ^ 3500 + 10 ^ 1026 < 2 ^ 3500) :
    3 ≤ k ∧ (11 : ℕ) ^ 2 ∣ y + 1 ∧ ¬ (11 : ℕ) ^ 3 ∣ y + 1 := by
  have hkLo : 3 ≤ k := by
    by_contra! hLow
    have hzSmall : z + 1 ≤ 242 * D := by
      rw [hz]
      exact Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide) (show k ≤ 2 by omega)))
    have hLinear : 122 * z + 1 ≤ 29524 * D := calc
      _ ≤ 122 * (z + 1) := by omega
      _ ≤ 122 * (242 * D) := Nat.mul_le_mul_left 122 hzSmall
      _ = _ := by rw [← Nat.mul_assoc]
    have hPowDvd : (11 : ℕ) ^ j ∣ 122 * z + 1 := by
      have hYDiv : (11 : ℕ) ^ j ∣ y + 1 := by
        rw [hy]
        exact ((dvd_refl (11 ^ j)).mul_left 2).mul_right A |>.mul_right r
      have hScaled := hYDiv.mul_left (122 * z)
      have hExpanded : 122 * z * (y + 1) = 11 ^ e + (122 * z + 1) := calc
        _ = 122 * (y * z) + 122 * z := by ring
        _ = _ := by rw [hRaw]; ac_rfl
      rw [hExpanded] at hScaled
      exact (Nat.dvd_add_iff_right (pow_dvd_pow 11 hj)).mpr hScaled
    have hjSmall : (11 : ℕ) ^ j ≤ 29524 * D :=
      (Nat.le_of_dvd (Nat.succ_pos _) hPowDvd).trans hLinear
    have hDSmall : D ≤ 10 ^ 508 := (Nat.le_mul_of_pos_left D hA).trans hCap
    let d := 244 * z * 11 ^ j * A + 122 * z + 1
    have hdPos : 0 < d := Nat.succ_pos _
    have hMain : 244 * z * 11 ^ j * A ≤ (244 * 242 * 29524) * (A * D) * D := calc
      _ ≤ 244 * (242 * D) * (29524 * D) * A :=
        Nat.mul_le_mul_right A
          (Nat.mul_le_mul (Nat.mul_le_mul_left 244 ((Nat.le_succ z).trans hzSmall)) hjSmall)
      _ = _ := by ring
    have hdBound : d ≤ 10 ^ 1026 := calc
      d = 244 * z * 11 ^ j * A + (122 * z + 1) := by dsimp only [d]; rw [Nat.add_assoc]
      _ ≤ (244 * 242 * 29524) * (A * D) * D + 29524 * D := Nat.add_le_add hMain hLinear
      _ ≤ (244 * 242 * 29524) * (10 ^ 508) * (10 ^ 508) + 29524 * 10 ^ 508 :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCap) hDSmall)
          (Nat.mul_le_mul_left _ hDSmall)
      _ ≤ _ := by decide +kernel
    have hIdentity : 11 ^ e + d = 244 * z * 11 ^ j * A * (r + 1) := calc
      _ = (1 + 11 ^ e) + 244 * z * 11 ^ j * A + 122 * z := by dsimp only [d]; ac_rfl
      _ = 122 * z * (y + 1) + 244 * z * 11 ^ j * A := by rw [← hRaw]; ring
      _ = _ := by rw [hy]; ring
    have hDiv : (2 : ℕ) ^ 3500 ∣ 11 ^ e + d :=
      hIdentity ▸ hr.mul_left _
    have hLess : 11 ^ e % 2 ^ 3500 + d < 2 ^ 3500 :=
      (Nat.add_le_add_left hdBound _).trans_lt hGap
    have hdLess : d < 2 ^ 3500 := (Nat.le_add_left d _).trans_lt hLess
    have hMod := Nat.mod_eq_zero_of_dvd hDiv
    rw [Nat.add_mod, Nat.mod_eq_of_lt hdLess, Nat.mod_eq_of_lt hLess] at hMod
    omega
  have hzDiv : (11 : ℕ) ^ 3 ∣ z + 1 := by
    rw [hz]
    exact ((pow_dvd_pow 11 hkLo).mul_left 2).mul_right D
  have hCongruence : (11 : ℕ) ^ 3 ∣ 122 * y + 1 := by
    have hScaled := hzDiv.mul_left (122 * y)
    have hExpanded : 122 * y * (z + 1) = 11 ^ e + (122 * y + 1) := calc
      _ = 122 * (y * z) + 122 * y := by ring
      _ = _ := by rw [hRaw]; ac_rfl
    rw [hExpanded] at hScaled
    exact (Nat.dvd_add_iff_right (pow_dvd_pow 11 (hkLo.trans hk))).mpr hScaled
  have hScaledEq : 122 * (y + 1) = (122 * y + 1) + 121 := by omega
  have hSquare : (11 : ℕ) ^ 2 ∣ 122 * (y + 1) := by
    rw [hScaledEq]
    exact Nat.dvd_add ((pow_dvd_pow 11 (by decide : 2 ≤ 3)).trans hCongruence) (dvd_refl _)
  have hSquareCancel : (11 : ℕ) ^ 2 ∣ y + 1 := by
    have hSub := Nat.dvd_sub hSquare (dvd_mul_right ((11 : ℕ) ^ 2) (y + 1))
    rw [show 122 * (y + 1) - 11 ^ 2 * (y + 1) = y + 1 by omega] at hSub
    exact hSub
  refine ⟨hkLo, hSquareCancel, ?_⟩
  intro hyDvd
  have hyScaled := hyDvd.mul_left 122
  rw [hScaledEq] at hyScaled
  exact (by decide : ¬ (11 : ℕ) ^ 3 ∣ 121)
    ((Nat.dvd_add_iff_right hCongruence).mpr hyScaled)

#print axioms two_eleven_supplier_weights_of_upper_gap

end OMA.Erdos1052Z11NineOneNonseedTwoElevenArithmetic
