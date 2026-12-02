import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenCleanPairArithmetic

open private terminal_eleven_weight_floor terminal_eleven_divides_shifted_nonseed
  nonseed_gives_small_congruence from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4000

private theorem supplier_weights_of_gap2722 {e r y z A D j k : ℕ}
    (hA : 0 < A) (hCap : A * D ≤ 2 ^ 638)
    (hj : j ≤ e) (hk : k ≤ e)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r)
    (hz : z + 1 = 2 * 11 ^ k * D)
    (hr : (2 : ℕ) ^ 2722 ∣ r + 1)
    (hGap : (11 : ℕ) ^ e % 2 ^ 2722 + 2 ^ 2705 < 2 ^ 2722) :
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
    have hDSmall : D ≤ 2 ^ 638 := (Nat.le_mul_of_pos_left D hA).trans hCap
    let d := 244 * z * 11 ^ j * A + 122 * z + 1
    have hdPos : 0 < d := Nat.succ_pos _
    have hMain : 244 * z * 11 ^ j * A ≤ (244 * 242 * 29524) * (A * D) * D := calc
      _ ≤ 244 * (242 * D) * (29524 * D) * A :=
        Nat.mul_le_mul_right A
          (Nat.mul_le_mul (Nat.mul_le_mul_left 244 ((Nat.le_succ z).trans hzSmall)) hjSmall)
      _ = _ := by ring
    have hdBound : d ≤ 2 ^ 2705 := calc
      d = 244 * z * 11 ^ j * A + (122 * z + 1) := by dsimp only [d]; rw [Nat.add_assoc]
      _ ≤ (244 * 242 * 29524) * (A * D) * D + 29524 * D := Nat.add_le_add hMain hLinear
      _ ≤ (244 * 242 * 29524) * (2 ^ 638) * (2 ^ 638) + 29524 * 2 ^ 638 :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCap) hDSmall)
          (Nat.mul_le_mul_left _ hDSmall)
      _ ≤ (2 : ℕ) ^ 1307 := (by decide +kernel :
        (244 * 242 * 29524) * (2 : ℕ) ^ 638 * 2 ^ 638 + 29524 * 2 ^ 638 < 2 ^ 1307).le
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by decide)
    have hIdentity : 11 ^ e + d = 244 * z * 11 ^ j * A * (r + 1) := calc
      _ = (1 + 11 ^ e) + 244 * z * 11 ^ j * A + 122 * z := by dsimp only [d]; ac_rfl
      _ = 122 * z * (y + 1) + 244 * z * 11 ^ j * A := by rw [← hRaw]; ring
      _ = _ := by rw [hy]; ring
    have hDiv : (2 : ℕ) ^ 2722 ∣ 11 ^ e + d :=
      hIdentity ▸ hr.mul_left _
    have hLess : 11 ^ e % 2 ^ 2722 + d < 2 ^ 2722 :=
      (Nat.add_le_add_left hdBound _).trans_lt hGap
    have hdLess : d < 2 ^ 2722 := (Nat.le_add_left d _).trans_lt hLess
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


/-- A small joint cofactor and the upper residue gap force a congruence
in the range of the small-coefficient modular exclusion. -/
theorem two_eleven_clean_pair_arithmetic {e r y z A D F w j k l : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 2 ^ 638) (hwLo : 2722 ≤ w) (hwHi : w ≤ 8313)
    (hje : j ≤ e) (hke : k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 2722 + 2 ^ 2705 < 2 ^ 2722)
    (hNoCong : ∀ {b x v : ℕ}, 2722 ≤ b → b ≤ 8313 →
      0 < x → x ≤ 2 ^ 647 → 0 < v → v ≤ 2 ^ 647 →
      x * 2 ^ b ≡ v [MOD 11 ^ 404] → False) : False := by
  have hAD : A * D ≤ 2 ^ 638 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hRDvd : (2 : ℕ) ^ 2722 ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hwLo).mul_right _).mul_right _
  obtain ⟨_, hySquare, hyCube⟩ :=
    supplier_weights_of_gap2722 hA hAD hje hke hRaw hy hz hRDvd hGap
  have h11 : (11 : ℕ) ≠ 1 := by decide
  have hjLo : 2 ≤ j := hjWeight.symm ▸
    (Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mp hySquare
  have hjHi : ¬ 3 ≤ j := fun h => hyCube
    ((Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mpr (hjWeight ▸ h))
  have hjTwo : j = 2 := by omega
  have hy' : y + 1 = 242 * A * r := by
    rw [hy, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide +kernel]
  have hCorrection : 1 + 59292 * (2 : ℕ) ^ 638 * 11 ^ 592 ≤ 2 ^ 2705 := by
    decide +kernel
  have hGap' : (11 : ℕ) ^ e % 2 ^ 2722 + (1 + 59292 * 2 ^ 638 * 11 ^ 592) < 2 ^ 2722 :=
    (Nat.add_le_add_left hCorrection _).trans_lt hGap
  have hk : 593 ≤ k := terminal_eleven_weight_floor hA hAD hwLo hRaw hy' hz hR hGap'
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hr (show 2 ≤ k by omega) hke hRaw hy' hz
  obtain ⟨x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
    nonseed_gives_small_congruence (cutoff := 187) (modExp := 404) (cap := 2 ^ 647)
      hr hA hD hF hCap (by decide +kernel) (by decide +kernel) hk hDvd hR
  exact hNoCong hwLo hwHi hxPos hxCap hvPos hvCap hMod

#print axioms two_eleven_clean_pair_arithmetic

end OMA.Erdos1052Z11NineTwoElevenCleanPairArithmetic
