import Erdos1052Z11NineThreeElevenSuccessorsLarge
import Erdos1052Z11NineTwoElevenChainPrefix
import Mathlib.Tactic.ClearExcept

namespace OMA.Erdos1052Z11NineEarlyNormalizedEleven

open private eleven_weight_dvd_complement_succ from Erdos1052Z11NineThreeElevenHighCases
open private supplier_weight_two_of_idle_weight from Erdos1052Z11NineTwoElevenChainPrefix
open private pow_eleven_ones45_eq_zero_extended from Erdos1052Z11NineThreeElevenSuccessorsLarge
open private upper_gap_of_ones45_eq_zero from Erdos1052Z11NineElevenSideLargeFactors

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 5000

/-- Dividing the eleven power out of the successor correction bounds the
terminal eleven weight and the total eleven exponent. -/
theorem nine_early_normalized_eleven {e y z r j k ell w A D F : ℕ}
    (hA : 0 < A) (hD : 0 < D) (hF : 0 < F) (hCap : A * D * F ≤ 2 ^ 1344)
    (hJ : j + k + ell ≤ e) (heHi : e ≤ 2262) (hj : j = padicValNat 11 (y + 1))
    (hwLo : 1472 ≤ w) (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hY : y + 1 = 2 * 11 ^ j * A * r) (hZ : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ ell * F) : j = 2 ∧ ell + 22 ≤ k ∧ e ≤ j + 2 * k + 794 := by
  let d := j + ell
  let K := 1 + 122 * z * (2 * 11 ^ j * A + 1)
  have hd : d ≤ e := by
    dsimp only [d]
    clear * - hJ
    omega
  have hPowE : (11 : ℕ) ^ e = 11 ^ d * 11 ^ (e - d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  have hAD : A * D ≤ (2 : ℕ) ^ 1344 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hKPos : 0 < K := Nat.add_pos_left Nat.zero_lt_one _
  have hKId : (11 : ℕ) ^ e + K = 11 ^ d * (61 * A * z * F * 2 ^ (w + 2)) := calc
    _ = (1 + 11 ^ e) + 122 * z + 244 * 11 ^ j * A * z := by dsimp only [K]; ring
    _ = 122 * z * (y + 1) + 244 * 11 ^ j * A * z := by rw [← hRaw]; ring
    _ = 244 * 11 ^ j * A * z * (r + 1) := by rw [hY]; ring
    _ = _ := by
      rw [hR]
      dsimp only [d]
      rw [pow_add (11 : ℕ) j ell, pow_add (2 : ℕ) w 2]
      ring
  have hKDvd : (11 : ℕ) ^ d ∣ K := by
    apply (Nat.dvd_add_iff_right (pow_dvd_pow 11 hd)).mpr
    rw [hKId]
    exact dvd_mul_right _ _
  obtain ⟨U, hU⟩ := hKDvd
  have hUPos : 0 < U := by
    by_contra! hUZ
    have hUZ : U = 0 := Nat.eq_zero_of_le_zero hUZ
    rw [hUZ, Nat.mul_zero] at hU
    exact hKPos.ne' hU
  have hDivided : (11 : ℕ) ^ (e - d) + U = 61 * A * z * F * 2 ^ (w + 2) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (11 : ℕ) ^ d)
    rw [Nat.mul_add, ← hPowE, ← hU, hKId]
  have hTwoDvd : (2 : ℕ) ^ (w + 2) ∣ 11 ^ (e - d) + U := by
    rw [hDivided]
    exact dvd_mul_left _ _
  have hwLarge : 45 ≤ w + 2 := by
    clear * - hwLo
    omega
  have hwShift : w + 2 - 45 = w - 43 := by
    clear * - w
    omega
  have hULower : (2 : ℕ) ^ (w - 43) < U := by
    have hExp : e - d ≤ 2410 := (Nat.sub_le _ _).trans (heHi.trans (by decide))
    have hGap := upper_gap_of_ones45_eq_zero (pow_eleven_ones45_eq_zero_extended hExp) hwLarge
    rw [hwShift] at hGap
    by_contra! hSmall
    have hSum : (11 : ℕ) ^ (e - d) % 2 ^ (w + 2) + U < 2 ^ (w + 2) :=
      (Nat.add_le_add_left hSmall _).trans_lt hGap
    have hUMod : U % 2 ^ (w + 2) = U := Nat.mod_eq_of_lt ((Nat.le_add_left _ _).trans_lt hSum)
    have hZero := Nat.mod_eq_zero_of_dvd hTwoDvd
    rw [Nat.add_mod, hUMod, Nat.mod_eq_of_lt hSum] at hZero
    exact (hUPos.trans_le (Nat.le_add_left _ _)).ne' hZero
  have hzBound : z ≤ 2 * 11 ^ k * D := (Nat.le_succ z).trans_eq hZ
  have hFactor : 2 * (11 : ℕ) ^ j * A + 1 ≤ 3 * (11 ^ j * A) := by
    rw [Nat.mul_assoc 2]
    have hPos : 0 < (11 : ℕ) ^ j * A := by positivity
    clear * - hPos
    omega
  have hKCap : K ≤ 733 * 2 ^ 1344 * 11 ^ (j + k) := calc
    K ≤ 1 + 122 * (2 * 11 ^ k * D) * (3 * (11 ^ j * A)) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 122 hzBound) hFactor) 1
    _ = 1 + 732 * ((A * D) * 11 ^ (j + k)) := by rw [pow_add]; ring
    _ ≤ 733 * ((A * D) * 11 ^ (j + k)) := by
      have hPos : 0 < (A * D) * (11 : ℕ) ^ (j + k) := by positivity
      clear * - hPos
      omega
    _ = 733 * (A * D) * 11 ^ (j + k) := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hAD)
  have hUCap : (11 : ℕ) ^ ell * U ≤ 733 * 2 ^ 1344 * 11 ^ k := by
    apply Nat.le_of_mul_le_mul_left (c := (11 : ℕ) ^ j) _ (by positivity)
    calc
      11 ^ j * (11 ^ ell * U) = K := by rw [← Nat.mul_assoc, ← pow_add]; exact hU.symm
      _ ≤ 733 * 2 ^ 1344 * 11 ^ (j + k) := hKCap
      _ = 11 ^ j * (733 * 2 ^ 1344 * 11 ^ k) := by rw [pow_add]; ac_rfl
  have hKey : (11 : ℕ) ^ ell * 2 ^ (w - 43) < 733 * 2 ^ 1344 * 11 ^ k :=
    (Nat.mul_lt_mul_of_pos_left hULower (by positivity)).trans_le hUCap
  have hEll : ell + 22 ≤ k := by
    by_contra! hSmall
    have hKLe : k ≤ ell + 21 := by
      clear * - hSmall
      omega
    have hShift : 1429 ≤ w - 43 := by
      clear * - hwLo
      omega
    have hReverse : 733 * (2 : ℕ) ^ 1344 * 11 ^ k < 11 ^ ell * 2 ^ (w - 43) := calc
      _ ≤ 733 * 2 ^ 1344 * 11 ^ (ell + 21) := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) hKLe)
      _ = 11 ^ ell * (733 * 2 ^ 1344 * 11 ^ 21) := by rw [pow_add]; ac_rfl
      _ < 11 ^ ell * 2 ^ 1429 := Nat.mul_lt_mul_of_pos_left (by decide +kernel) (by positivity)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hShift)
    exact hKey.not_ge hReverse.le
  have hjTwo : j = 2 := by
    have hzDvd : (11 : ℕ) ^ k ∣ z + 1 := by
      rw [hZ]
      exact ((dvd_refl _).mul_left 2).mul_right D
    have hComm : (122 * y) * z = 1 + (11 : ℕ) ^ e := (Nat.mul_assoc _ _ _).trans hRaw
    have hke : k ≤ e := by
      clear * - hJ
      omega
    have hk : 3 ≤ k := by
      clear * - hEll
      omega
    exact supplier_weight_two_of_idle_weight hk
      (eleven_weight_dvd_complement_succ hke hComm hzDvd) hj
  have hBinaryShift : (2 : ℕ) ^ w = 2 ^ 43 * 2 ^ (w - 43) := by
    have hw : 43 ≤ w := by
      clear * - hwLo
      omega
    rw [← pow_add, Nat.add_sub_of_le hw]
  have hKeyShift : (2 : ℕ) ^ w * 11 ^ ell < 2 ^ 43 * (733 * 2 ^ 1344 * 11 ^ k) := calc
    _ = 2 ^ 43 * (11 ^ ell * 2 ^ (w - 43)) := by rw [hBinaryShift]; ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_left hKey (by positivity)
  have hRawBound : (11 : ℕ) ^ e < 488 * 2 ^ 1344 * 11 ^ (j + k) * (2 ^ w * 11 ^ ell) := calc
    _ < 122 * (y * z) := by rw [hRaw]; exact Nat.lt_add_of_pos_left Nat.zero_lt_one
    _ ≤ 122 * ((y + 1) * (z + 1)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    _ ≤ 122 * ((2 * 11 ^ j * A * (r + 1)) * (z + 1)) := by
      rw [hY]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    _ = 488 * (A * D * F) * 11 ^ (j + k) * (2 ^ w * 11 ^ ell) := by
      rw [hZ, hR, pow_add (11 : ℕ) j k]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hCap))
  have hBound : (11 : ℕ) ^ e < 11 ^ (j + 2 * k + 795) := calc
    _ < 488 * 2 ^ 1344 * 11 ^ (j + k) * (2 ^ w * 11 ^ ell) := hRawBound
    _ < 488 * 2 ^ 1344 * 11 ^ (j + k) * (2 ^ 43 * (733 * 2 ^ 1344 * 11 ^ k)) :=
      Nat.mul_lt_mul_of_pos_left hKeyShift (by positivity)
    _ = (488 * 733) * 2 ^ 2731 * 11 ^ (j + 2 * k) := by
      have hAdd : j + 2 * k = j + k + k := by
        clear * - j k
        omega
      rw [hAdd, pow_add (11 : ℕ) (j + k) k, show (2 : ℕ) ^ 2731 = 2 ^ 1344 * 2 ^ 43 * 2 ^ 1344 by
        rw [← pow_add, ← pow_add]]
      ac_rfl
    _ < 11 ^ 795 * 11 ^ (j + 2 * k) := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _ = _ := by rw [← pow_add, Nat.add_comm 795]
  have hCut := (Nat.pow_lt_pow_iff_right (by decide : (1 : ℕ) < 11)).mp hBound
  refine ⟨hjTwo, hEll, ?_⟩
  clear * - hCut
  omega

#print axioms nine_early_normalized_eleven

end OMA.Erdos1052Z11NineEarlyNormalizedEleven
