import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace OMA.Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 7500

private theorem terminal_eleven_weight_floor {e r y z A D w k l F bound binExp last : ℕ}
    (hA : 0 < A) (hOrdinary : A * D ≤ bound) (hw : binExp ≤ w)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 242 * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hr : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ binExp + (1 + 59292 * bound * 11 ^ last) < 2 ^ binExp) :
    last + 1 ≤ k := by
  by_contra! hSmall
  let d := 1 + 122 * (242 * A + 1) * z
  have hdPos : 0 < d := by dsimp only [d]; omega
  have hScale : 242 * A + 1 ≤ 243 * A := by omega
  have hzCap : z ≤ 2 * 11 ^ last * D := by
    apply Nat.le_trans (Nat.le_succ z)
    change z + 1 ≤ _
    rw [hz]
    exact Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right (by decide) (show k ≤ last by omega)))
  have hdCap : d ≤ 1 + 59292 * bound * 11 ^ last := calc
    _ ≤ 1 + 122 * (243 * A) * (2 * 11 ^ last * D) :=
      Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ hScale) hzCap) _
    _ = 1 + 59292 * (A * D) * 11 ^ last := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hOrdinary)) _
  have hCorrection : 11 ^ e + d = 122 * 242 * A * z * (r + 1) := calc
    _ = 11 ^ e + (1 + 122 * z) + 122 * 242 * A * z := by dsimp only [d]; ring
    _ = (1 + 11 ^ e) + 122 * z + 122 * 242 * A * z := by ac_rfl
    _ = 122 * z * (y + 1) + 122 * 242 * A * z := by rw [← hRaw]; ring
    _ = _ := by rw [hy]; ring
  have hrDiv : (2 : ℕ) ^ binExp ∣ r + 1 := by
    rw [hr]
    exact ((pow_dvd_pow 2 hw).mul_right _).mul_right _
  have hDvd : (2 : ℕ) ^ binExp ∣ 11 ^ e + d := hCorrection ▸ hrDiv.mul_left _
  have hLess : 11 ^ e % 2 ^ binExp + d < 2 ^ binExp :=
    (Nat.add_le_add_left hdCap _).trans_lt hGap
  have hdLess : d < 2 ^ binExp := (Nat.le_add_left d _).trans_lt hLess
  have hZero := Nat.mod_eq_zero_of_dvd hDvd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdLess, Nat.mod_eq_of_lt hLess] at hZero
  omega

private theorem terminal_eleven_divides_shifted_nonseed {e r y z A D k : ℕ}
    (hA : 0 < A) (hr : 0 < r) (hk : 2 ≤ k) (hke : k ≤ e)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 242 * A * r) (hz : z + 1 = 2 * 11 ^ k * D) :
    (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1 := by
  have hzDiv : (11 : ℕ) ^ k ∣ z + 1 := by
    rw [hz]
    exact ((dvd_refl ((11 : ℕ) ^ k)).mul_left 2).mul_right D
  have hScaled := hzDiv.mul_left (122 * y)
  have hExpanded : 122 * y * (z + 1) = 11 ^ e + (122 * y + 1) := calc
    _ = 122 * (y * z) + 122 * y := by ring
    _ = _ := by rw [hRaw]; ac_rfl
  rw [hExpanded] at hScaled
  have hYDvd : (11 : ℕ) ^ k ∣ 122 * y + 1 :=
    (Nat.dvd_add_iff_right (pow_dvd_pow 11 hke)).mpr hScaled
  have hPositive : 1 ≤ 244 * A * r := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hA) hr)
  have hLinear : 121 * (244 * A * r - 1) = 122 * y + 1 := by
    have hScale : 122 * (242 * A * r) = 121 * (244 * A * r) := by ring
    rw [← hy, Nat.mul_add, Nat.mul_one] at hScale
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  have hPower : (11 : ℕ) ^ k = 121 * 11 ^ (k - 2) := by
    conv_lhs => rw [show k = 2 + (k - 2) by omega, pow_add]
    rfl
  rw [hPower, ← hLinear] at hYDvd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 121) hYDvd

private theorem nonseed_gives_small_congruence {r A D F w l k bound cutoff modExp cap : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ bound) (hCut : 244 * bound + 1 < 11 ^ cutoff)
    (hOutputCap : 244 * bound + 1 ≤ cap) (hExp : cutoff + modExp + 2 ≤ k)
    (hDivisor : (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ cap ∧ 0 < y ∧ y ≤ cap ∧
      x * 2 ^ w ≡ y [MOD 11 ^ modExp] := by
  let x := 244 * A * F
  let d := 244 * A + 1
  let c := 244 * A * r - 1
  have hAF : A * F ≤ bound := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := Nat.mul_right_comm _ _ _
    _ ≤ _ := hCap
  have hACap : A ≤ bound := (Nat.le_mul_of_pos_right _ hF).trans hAF
  have hDCap : d ≤ 244 * bound + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 244 hACap) 1
  have hDPos : 0 < d := Nat.succ_pos _
  have hIdentity : 11 ^ l * (x * 2 ^ w) = c + d := calc
    _ = 244 * A * (r + 1) := by rw [hR]; dsimp only [x]; ring
    _ = _ := by
      rw [Nat.mul_add, Nat.mul_one]
      dsimp only [c, d]
      have hr1 : 1 ≤ 244 * A * r :=
        Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) hA) hr)
      omega
  have hL : l < cutoff := by
    by_contra! hLarge
    have hC : (11 : ℕ) ^ cutoff ∣ c := (pow_dvd_pow 11 (by omega)).trans hDivisor
    have hSum : (11 : ℕ) ^ cutoff ∣ c + d :=
      hIdentity ▸ (pow_dvd_pow 11 hLarge).mul_right _
    have hDvd := (Nat.dvd_add_iff_right hC).mpr hSum
    have hBad := Nat.le_of_dvd hDPos hDvd
    exact hCut.not_ge
      (Nat.le_trans hBad hDCap)
  obtain ⟨z, hZ⟩ := (pow_dvd_pow 11 (show l + modExp ≤ k - 2 by omega)).trans hDivisor
  change c = 11 ^ (l + modExp) * z at hZ
  have hC : (11 : ℕ) ^ l ∣ c := (pow_dvd_pow 11 (by omega)).trans hDivisor
  have hSum : (11 : ℕ) ^ l ∣ c + d := hIdentity ▸ dvd_mul_right _ _
  obtain ⟨y, hY⟩ := (Nat.dvd_add_iff_right hC).mpr hSum
  have hPowPos : 0 < (11 : ℕ) ^ l := Nat.pow_pos (by decide)
  have hCancel : x * 2 ^ w = y + 11 ^ modExp * z := by
    apply Nat.eq_of_mul_eq_mul_left hPowPos
    rw [hIdentity, hZ, hY, pow_add (11 : ℕ), Nat.mul_add]
    ac_rfl
  have hMod : x * 2 ^ w ≡ y [MOD 11 ^ modExp] := by
    rw [hCancel]
    have hZero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ((11 : ℕ) ^ modExp) z)
    simpa only [Nat.add_zero] using hZero.add_left y
  have hxCap : x ≤ cap := calc
    _ = 244 * (A * F) := by simp only [x, Nat.mul_assoc]
    _ ≤ 244 * bound := Nat.mul_le_mul_left 244 hAF
    _ ≤ _ := (Nat.le_succ _).trans hOutputCap
  have hyPos : 0 < y := by
    by_contra! hy
    rw [show y = 0 by omega, Nat.mul_zero] at hY
    exact hDPos.ne' hY
  have hyCap : y ≤ cap := calc
    _ ≤ 11 ^ l * y := by simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_right y hPowPos
    _ = d := hY.symm
    _ ≤ 244 * bound + 1 := hDCap
    _ ≤ _ := hOutputCap
  exact ⟨x, y, Nat.mul_pos (Nat.mul_pos (by decide) hA) hF, hxCap, hyPos, hyCap, hMod⟩

/-- The single large nonseed configuration with two eleven factors
is excluded above the high binary successor cutoff. -/
theorem one_nonseed_two_eleven_excluded_high
    {e r y z A D F w k l : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 426) (hwLo : 6867 ≤ w) (hwHi : w ≤ 213670)
    (hke : k ≤ e) (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 242 * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 6867 + (1 + 59292 * 10 ^ 426 * 11 ^ 1566) < 2 ^ 6867)
    (hNoCong : ∀ {a x y : ℕ}, 6867 ≤ a → a ≤ 213670 →
      0 < x → x ≤ 244 * 10 ^ 508 → 0 < y → y ≤ 244 * 10 ^ 508 →
      x * 2 ^ a ≡ y [MOD 11 ^ 1100] → False) : False := by
  have hAD : A * D ≤ 10 ^ 426 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hk := terminal_eleven_weight_floor hA hAD hwLo hRaw hy hz hR hGap
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hr (show 2 ≤ k by omega) hke hRaw hy hz
  obtain ⟨x, y, hxPos, hxCap, hyPos, hyCap, hMod⟩ :=
    nonseed_gives_small_congruence (cutoff := 412) (modExp := 1100) (cap := 244 * 10 ^ 508)
      hr hA hD hF hCap (by decide +kernel) (by decide +kernel) (by omega) hDvd hR
  exact hNoCong hwLo hwHi hxPos hxCap hyPos hyCap hMod

#print axioms one_nonseed_two_eleven_excluded_high

end OMA.Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
