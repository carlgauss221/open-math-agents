import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenAsymArithmetic

open private terminal_eleven_weight_floor terminal_eleven_divides_shifted_nonseed
  from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

/-- A residue gap and the ordinary cofactor budget force an eleven weight
of two at the supplier, and at least three at the other factor. -/
theorem two_eleven_supplier_weights_of_gap {e r y z A D j k C W gap : ℕ}
    (hA : 0 < A) (hCap : A * D ≤ C)
    (hj : j ≤ e) (hk : k ≤ e)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r)
    (hz : z + 1 = 2 * 11 ^ k * D)
    (hr : (2 : ℕ) ^ W ∣ r + 1)
    (hCorrectionCap : (244 * 242 * 29524) * C * C + 29524 * C ≤ gap)
    (hGap : (11 : ℕ) ^ e % 2 ^ W + gap < 2 ^ W) :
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
    have hDSmall : D ≤ C := (Nat.le_mul_of_pos_left D hA).trans hCap
    let d := 244 * z * 11 ^ j * A + 122 * z + 1
    have hdPos : 0 < d := Nat.succ_pos _
    have hMain : 244 * z * 11 ^ j * A ≤ (244 * 242 * 29524) * (A * D) * D := calc
      _ ≤ 244 * (242 * D) * (29524 * D) * A :=
        Nat.mul_le_mul_right A
          (Nat.mul_le_mul (Nat.mul_le_mul_left 244 ((Nat.le_succ z).trans hzSmall)) hjSmall)
      _ = _ := by ring
    have hdBound : d ≤ gap := calc
      d = 244 * z * 11 ^ j * A + (122 * z + 1) := by dsimp only [d]; rw [Nat.add_assoc]
      _ ≤ (244 * 242 * 29524) * (A * D) * D + 29524 * D := Nat.add_le_add hMain hLinear
      _ ≤ (244 * 242 * 29524) * C * C + 29524 * C :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hCap) hDSmall)
          (Nat.mul_le_mul_left _ hDSmall)
      _ ≤ _ := hCorrectionCap
    have hIdentity : 11 ^ e + d = 244 * z * 11 ^ j * A * (r + 1) := calc
      _ = (1 + 11 ^ e) + 244 * z * 11 ^ j * A + 122 * z := by dsimp only [d]; ac_rfl
      _ = 122 * z * (y + 1) + 244 * z * 11 ^ j * A := by rw [← hRaw]; ring
      _ = _ := by rw [hy]; ring
    have hDiv : (2 : ℕ) ^ W ∣ 11 ^ e + d :=
      hIdentity ▸ hr.mul_left _
    have hLess : 11 ^ e % 2 ^ W + d < 2 ^ W :=
      (Nat.add_le_add_left hdBound _).trans_lt hGap
    have hdLess : d < 2 ^ W := (Nat.le_add_left d _).trans_lt hLess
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

/-- Cancelling the eleven power in the successor gives an asymmetric
congruence. The right coefficient retains the full divisor `11 ^ l`. -/
theorem nonseed_asymmetric_exact {r A D F w l k C cut K : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ C) (hCut : 244 * C + 1 < 11 ^ cut)
    (hCutExp : cut ≤ K - 2) (hK : K ≤ k)
    (hDivisor : (11 : ℕ) ^ (k - 2) ∣ 244 * A * r - 1)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F) :
    l < cut ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * C ∧ 0 < v ∧
      v ≤ (244 * C + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (K - 2 - l)] := by
  let x := 244 * A * F
  let c := 244 * A * r - 1
  let d := 244 * A + 1
  have hAF : A * F ≤ C := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := Nat.mul_right_comm _ _ _
    _ ≤ _ := hCap
  have hACap : A ≤ C := (Nat.le_mul_of_pos_right _ hF).trans hAF
  have hdCap : d ≤ 244 * C + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 244 hACap) 1
  have hdPos : 0 < d := Nat.succ_pos _
  have hIdentity : 11 ^ l * (x * 2 ^ w) = c + d := calc
    _ = 244 * A * (r + 1) := by rw [hR]; dsimp only [x]; ring
    _ = _ := by
      rw [Nat.mul_add, Nat.mul_one]
      dsimp only [c, d]
      have hrOne : 1 ≤ 244 * A * r := Nat.mul_pos (Nat.mul_pos (by decide) hA) hr
      omega
  have hL : l < cut := by
    by_contra! hLarge
    have hcDvd : (11 : ℕ) ^ cut ∣ c := (pow_dvd_pow 11 (by omega)).trans hDivisor
    have hSumDvd : (11 : ℕ) ^ cut ∣ c + d :=
      hIdentity ▸ (pow_dvd_pow 11 hLarge).mul_right _
    have hdDvd := (Nat.dvd_add_iff_right hcDvd).mpr hSumDvd
    exact hCut.not_ge ((Nat.le_of_dvd hdPos hdDvd).trans hdCap)
  have hcDvd : (11 : ℕ) ^ l ∣ c := (pow_dvd_pow 11 (by omega)).trans hDivisor
  have hSumDvd : (11 : ℕ) ^ l ∣ c + d := hIdentity ▸ dvd_mul_right _ _
  have hdDvd := (Nat.dvd_add_iff_right hcDvd).mpr hSumDvd
  let v := d / 11 ^ l
  have hvEq : 11 ^ l * v = d := Nat.mul_div_cancel' hdDvd
  have hPowPos : 0 < (11 : ℕ) ^ l := Nat.pow_pos (by decide)
  have hvPos : 0 < v := Nat.div_pos (Nat.le_of_dvd hdPos hdDvd) hPowPos
  have hvCap : v ≤ (244 * C + 1) / 11 ^ l := Nat.div_le_div_right hdCap
  obtain ⟨t, ht⟩ :=
    (pow_dvd_pow 11 (show l + (K - 2 - l) ≤ k - 2 by omega)).trans hDivisor
  change c = 11 ^ (l + (K - 2 - l)) * t at ht
  have hCancel : x * 2 ^ w = v + 11 ^ (K - 2 - l) * t := by
    apply Nat.eq_of_mul_eq_mul_left hPowPos
    rw [hIdentity, ht, ← hvEq, pow_add (11 : ℕ), Nat.mul_add]
    ac_rfl
  have hMod : x * 2 ^ w ≡ v [MOD 11 ^ (K - 2 - l)] := by
    rw [hCancel]
    have hZero := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ((11 : ℕ) ^ (K - 2 - l)) t)
    simpa only [Nat.add_zero] using hZero.add_left v
  have hxCap : x ≤ 244 * C := by
    dsimp only [x]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 244 hAF
  exact ⟨hL, x, v, Nat.mul_pos (Nat.mul_pos (by decide) hA) hF, hxCap, hvPos, hvCap, hMod⟩

/-- From the two residue-gap bounds, orient the eleven supplier, force the
idle factor's exponent to reach `K`, and retain the exact asymmetric bound. -/
theorem two_eleven_asym_arithmetic {e r y z A D F w j k l C cut K W gap : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ C) (hCut : 244 * C + 1 < 11 ^ cut)
    (hCutExp : cut ≤ K - 2) (hw : W ≤ w)
    (hje : j ≤ e) (hke : k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hOrientCap : (244 * 242 * 29524) * C * C + 29524 * C ≤ gap)
    (hFloorCap : 1 + 59292 * C * 11 ^ (K - 1) ≤ gap)
    (hGap : (11 : ℕ) ^ e % 2 ^ W + gap < 2 ^ W) :
    l < cut ∧ ∃ x v : ℕ, 0 < x ∧ x ≤ 244 * C ∧ 0 < v ∧
      v ≤ (244 * C + 1) / 11 ^ l ∧ x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (K - 2 - l)] := by
  have hAD : A * D ≤ C := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hRDvd : (2 : ℕ) ^ W ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hw).mul_right _).mul_right _
  obtain ⟨hThree, hySquare, hyCube⟩ :=
    two_eleven_supplier_weights_of_gap hA hAD hje hke hRaw hy hz hRDvd hOrientCap hGap
  have h11 : (11 : ℕ) ≠ 1 := by decide
  have hjLo : 2 ≤ j := hjWeight.symm ▸
    (Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mp hySquare
  have hjHi : ¬ 3 ≤ j := fun h => hyCube
    ((Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mpr (hjWeight ▸ h))
  have hjTwo : j = 2 := by omega
  have hy' : y + 1 = 242 * A * r := by
    rw [hy, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide +kernel]
  have hk := terminal_eleven_weight_floor hA hAD hw hRaw hy' hz hR
    ((Nat.add_le_add_left hFloorCap _).trans_lt hGap)
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hr (show 2 ≤ k by omega) hke hRaw hy' hz
  exact nonseed_asymmetric_exact hr hA hD hF hCap hCut hCutExp (by omega) hDvd hR

#print axioms two_eleven_supplier_weights_of_gap
#print axioms nonseed_asymmetric_exact
#print axioms two_eleven_asym_arithmetic

end OMA.Erdos1052Z11NineTwoElevenAsymArithmetic
