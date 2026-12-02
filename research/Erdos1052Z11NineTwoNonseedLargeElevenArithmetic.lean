import Erdos1052Z11ElevenSeedPositiveCorrection
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.Erdos1052Z11NineTwoNonseedLargeElevenArithmetic

open OMA.Erdos1052Z11ElevenSeedPositiveCorrection (positive_correction_not_dvd)

set_option Elab.async false

private theorem larger_eleven_weight_gt_at_binary_bound {e r s A D j C low cut bound : ℕ}
    (hAD : A * D ≤ C) (hSmall : padicValNat 2 (r + 1) ≤ bound)
    (hLarge : low ≤ padicValNat 2 (s + 1))
    (hR : r + 1 = 2 ^ (padicValNat 2 (r + 1)) * 11 ^ j * D)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hResidue : (11 : ℕ) ^ e % 2 ^ (low + 2) + (244 * C * 2 ^ bound * 11 ^ cut + 123) <
      2 ^ (low + 2)) : cut < padicValNat 11 (r + 1) := by
  by_contra! hEleven
  have hJDvd : (11 : ℕ) ^ j ∣ r + 1 := by
    rw [hR]
    exact ((dvd_refl ((11 : ℕ) ^ j)).mul_left (2 ^ padicValNat 2 (r + 1))).mul_right D
  have hValuation := (@padicValNat_dvd_iff 11 j ⟨by decide⟩ (r + 1)).mp hJDvd
  have hj : j ≤ padicValNat 11 (r + 1) :=
    hValuation.resolve_left (Nat.succ_ne_zero r)
  have hRCap : r ≤ (2 : ℕ) ^ bound * 11 ^ cut * D := calc
    r ≤ r + 1 := Nat.le_succ r
    _ = _ := hR
    _ ≤ _ := Nat.mul_le_mul_right D (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hSmall)
      (Nat.pow_le_pow_right (by decide) (hj.trans hEleven)))
  have hScaledCap : 244 * A * r ≤ 244 * C * 2 ^ bound * 11 ^ cut := calc
    _ ≤ 244 * A * ((2 : ℕ) ^ bound * 11 ^ cut * D) := Nat.mul_le_mul_left _ hRCap
    _ = 244 * (A * D) * 2 ^ bound * 11 ^ cut := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 244 hAD))
  have hCorrection : 244 * A * r * (s + 1) = 11 ^ e + (244 * A * r + 123) := by
    rw [Nat.mul_add, Nat.mul_one, hRaw, Nat.add_assoc, Nat.add_comm 123 (244 * A * r)]
  have hFour : (2 : ℕ) ^ 2 ∣ 244 * A * r :=
    ((by decide : (2 : ℕ) ^ 2 ∣ 244).mul_right A).mul_right r
  have hDvdS : (2 : ℕ) ^ low ∣ s + 1 := (pow_dvd_pow 2 hLarge).trans pow_padicValNat_dvd
  have hDiv := mul_dvd_mul hFour hDvdS
  rw [← pow_add, Nat.add_comm 2 low, hCorrection] at hDiv
  exact positive_correction_not_dvd (Nat.add_pos_right _ (by decide : 0 < 123))
    (Nat.add_le_add_right hScaledCap 123) hResidue hDiv

/-- A large binary valuation of the partner forces a large eleven-adic valuation. -/
theorem larger_eleven_weight_gt_of_binary_partner {e r s A D j C low cut : ℕ}
    (hAD : A * D ≤ C) (hSmall : padicValNat 2 (r + 1) ≤ 1712)
    (hLarge : low ≤ padicValNat 2 (s + 1))
    (hR : r + 1 = 2 ^ (padicValNat 2 (r + 1)) * 11 ^ j * D)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hResidue : (11 : ℕ) ^ e % 2 ^ (low + 2) + (244 * C * 2 ^ 1712 * 11 ^ cut + 123) <
      2 ^ (low + 2)) : cut < padicValNat 11 (r + 1) :=
  larger_eleven_weight_gt_at_binary_bound (bound := 1712) hAD hSmall hLarge hR hRaw hResidue

#print axioms larger_eleven_weight_gt_of_binary_partner

end OMA.Erdos1052Z11NineTwoNonseedLargeElevenArithmetic
