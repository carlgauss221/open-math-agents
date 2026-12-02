import Erdos1052Z11NineDirectElevenOppositeWeightArithmetic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineDirectElevenEliminationArithmetic

open OMA.Erdos1052Z11NineDirectElevenSmallBinary (two_direct_eleven_small_binary)
open OMA.Erdos1052Z11NineDirectElevenLowLeafArithmetic
  (two_direct_nonseeds_eleven_low_leaf_weights two_direct_nonseeds_eleven_power_lt_of_low_second)
open OMA.Erdos1052Z11NineDirectElevenOppositeWeightArithmetic (two_direct_eleven_low_second_excluded)
open private eleven_power_dvd_other_correction from Erdos1052Z11NineTwoNonseedElevenPowerBound

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 13000000
set_option exponentiation.threshold 55000

private theorem right_binary_cut :
    (244 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (1709 + 2 * 18399) * 11 ^ 980 ≤ 11 ^ 13094 := by
  decide +kernel

private theorem right_binary_floor {e a b : ℕ} (he : 13094 ≤ e) (ha : a ≤ 1709)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (a + b + b) * 11 ^ 980) :
    18400 ≤ b := by
  by_contra! hb
  have hExp : a + b + b ≤ 1709 + 2 * 18399 := by omega
  have hBound := Nat.mul_le_mul_right ((11 : ℕ) ^ 980)
    (Nat.mul_le_mul_left ((244 * (10 : ℕ) ^ 508) ^ 2)
      (Nat.pow_le_pow_right Nat.zero_lt_two hExp))
  exact hPower.not_ge (Nat.le_trans hBound
    (Nat.le_trans right_binary_cut (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) he)))

private theorem positive_small_congruence {e r s a b j k A D F : ℕ}
    (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508) (he : 1 ≤ e) (hGap : k + 1100 ≤ j)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ 244 * 10 ^ 508 ∧ 0 < y ∧ y ≤ 244 * 10 ^ 508 ∧
      x * 2 ^ b ≡ y [MOD 11 ^ 1100] := by
  let x := 244 * A * F
  let delta := 244 * A - 123
  let correction := 123 + 244 * A * s
  have hJDvd : (11 : ℕ) ^ j ∣ correction :=
    eleven_power_dvd_other_correction hs hA he hRaw hR
  have hFactor : 244 * A * (s + 1) = 11 ^ k * (x * 2 ^ b) := by
    rw [hS]
    dsimp only [x]
    ac_rfl
  have hA1 : 1 ≤ A := by omega
  have hCLe : 244 * 1 ≤ 244 * A := Nat.mul_le_mul_left _ hA1
  have hSum : 244 * A * (s + 1) = correction + delta := by
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only [correction, delta]
    omega
  have hZDvd : (11 : ℕ) ^ k ∣ correction := (pow_dvd_pow 11 (by omega)).trans hJDvd
  have hWholeDvd : (11 : ℕ) ^ k ∣ 244 * A * (s + 1) := hFactor.symm ▸ dvd_mul_right _ _
  have hDeltaDvd : (11 : ℕ) ^ k ∣ delta := by
    have hSub := Nat.dvd_sub hWholeDvd hZDvd
    rw [hSum, Nat.add_sub_cancel_left] at hSub
    exact hSub
  obtain ⟨y, hY⟩ := hDeltaDvd
  obtain ⟨z, hZ⟩ := (pow_dvd_pow 11 hGap).trans hJDvd
  have hPowerPos : 0 < (11 : ℕ) ^ k := Nat.pow_pos (by decide)
  have hBig : 11 ^ k * (x * 2 ^ b) = 11 ^ k * (y + 11 ^ 1100 * z) := by
    rw [← hFactor, hSum, hZ, hY, pow_add (11 : ℕ), Nat.mul_add]
    ac_rfl
  have hLinear := Nat.eq_of_mul_eq_mul_left hPowerPos hBig
  have hMod : x * 2 ^ b ≡ y [MOD 11 ^ 1100] := by
    rw [hLinear]
    have hZero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ((11 : ℕ) ^ 1100) z)
    simpa only [Nat.add_zero] using hZero.add_left y
  have hAF : A * F ≤ 10 ^ 508 := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := Nat.mul_right_comm _ _ _
    _ ≤ _ := hCap
  have hxCap : x ≤ 244 * 10 ^ 508 := by
    rw [show x = 244 * (A * F) by simp only [x, Nat.mul_assoc]]
    exact Nat.mul_le_mul_left 244 hAF
  have hDeltaPos : 0 < delta := by
    dsimp only [delta]
    omega
  have hyPos : 0 < y := by
    by_contra! hNot
    have hy0 : y = 0 := by omega
    rw [hy0, Nat.mul_zero] at hY
    exact hDeltaPos.ne' hY
  have hyCap : y ≤ 244 * 10 ^ 508 := calc
    _ ≤ 11 ^ k * y := by simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_right y hPowerPos
    _ = delta := hY.symm
    _ ≤ 244 * A := Nat.sub_le _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_mul_of_pos_right _ hF) hAF)
  exact ⟨x, y, Nat.mul_pos (Nat.mul_pos (by decide) hA) hF, hxCap, hyPos, hyCap, hMod⟩

/-- The checked gaps and the bounded eleven-adic congruence test
exclude the terminal pair under the joint cofactor and binary weight bounds. -/
theorem two_direct_eleven_no_terminal_pair {e r s a b j k A D F : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508) (heLo : 13094 ≤ e) (hBudget : a + b ≤ 213670)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F)
    (hLower : 244 * 10 ^ 508 < ((11 : ℕ) ^ e + 123) % 2 ^ 1710)
    (hUpper : ((11 : ℕ) ^ e + 123) % 2 ^ 8950 +
      244 * 10 ^ 508 * 2 ^ 1709 * 11 ^ 1589 < 2 ^ 8950)
    (hNoCong : ∀ {w x y : ℕ}, 18400 ≤ w → w ≤ 213670 →
      0 < x → x ≤ 244 * 10 ^ 508 → 0 < y → y ≤ 244 * 10 ^ 508 →
      x * 2 ^ w ≡ y [MOD 11 ^ 1100] → False) : False := by
  have hOne : 1 ≤ e := by omega
  have hLeftLow {r' s' a' b' j' k' D' F' : ℕ}
      (hr' : 0 < r') (hs' : 0 < s') (hD' : 0 < D') (hF' : 0 < F')
      (hCap' : A * D' * F' ≤ 10 ^ 508)
      (hRaw' : 244 * A * r' * s' = 11 ^ e + 123)
      (hR' : r' + 1 = 2 ^ a' * 11 ^ j' * D') (hS' : s' + 1 = 2 ^ b' * 11 ^ k' * F')
      (ha : a' ≤ 1709) (hbHi : b' ≤ 213670) : False := by
    obtain ⟨hEleven, _, hLeft⟩ :=
      two_direct_nonseeds_eleven_low_leaf_weights hr' hs' hA hD' hF' hCap' heLo hRaw' hR' hS'
    have hbLo : 18400 ≤ b' := by
      by_cases hk : k' ≤ 490
      · exact right_binary_floor heLo ha
          (two_direct_nonseeds_eleven_power_lt_of_low_second hs' hA hD' hCap' hOne hk hRaw' hR' hS')
      · have hj := hEleven.resolve_right hk
        have hMass := hLeft ha hj
        omega
    have hJ : 1590 ≤ j' := by
      by_contra! hSmall
      have hRawSwap : 244 * A * s' * r' = 11 ^ e + 123 := by
        rwa [Nat.mul_right_comm (244 * A) s' r']
      have hCapSwap : A * F' * D' ≤ 10 ^ 508 := by rwa [Nat.mul_right_comm A F' D']
      exact two_direct_eleven_low_second_excluded hr' hA hF' hCapSwap hRawSwap
        hS' hR' hUpper (by omega) ha (by omega)
    have hk : k' ≤ 490 := hEleven.resolve_left (by omega)
    obtain ⟨x, y, hx, hxCap, hy, hyCap, hMod⟩ :=
      positive_small_congruence hs' hA hD' hF' hCap' hOne (by omega) hRaw' hR' hS'
    exact hNoCong hbLo hbHi hx hxCap hy hyCap hMod
  rcases two_direct_eleven_small_binary hD hF hCap hRaw hR hS hLower with ha | hb
  · exact hLeftLow hr hs hD hF hCap hRaw hR hS ha (by omega)
  · have hRawSwap : 244 * A * s * r = 11 ^ e + 123 := by
      rwa [Nat.mul_right_comm (244 * A) s r]
    have hCapSwap : A * F * D ≤ 10 ^ 508 := by rwa [Nat.mul_right_comm A F D]
    exact hLeftLow hs hr hF hD hCapSwap hRawSwap hS hR hb (by omega)

#print axioms two_direct_eleven_no_terminal_pair

end OMA.Erdos1052Z11NineDirectElevenEliminationArithmetic
