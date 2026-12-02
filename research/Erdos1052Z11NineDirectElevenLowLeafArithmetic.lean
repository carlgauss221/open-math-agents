import Erdos1052Z11NineTwoNonseedElevenPowerBound
import Erdos1052Z11NineTwoNonseedElevenCapConstants
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineDirectElevenLowLeafArithmetic

open OMA.Erdos1052Z11NineTwoNonseedElevenCapConstants (near_correction_lt_eleven_pow_491)
open private eleven_power_dvd_successor eleven_power_dvd_other_correction correction_lt_full_successor
  from Erdos1052Z11NineTwoNonseedElevenPowerBound

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 50000

/-- Retain the binary exponent of the second leaf separately in the power bound. -/
theorem two_direct_nonseeds_eleven_power_lt_of_low_second {e r s a b j k A D F C L : ℕ}
    (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hCap : A * D * F ≤ C)
    (he : 1 ≤ e) (hk : k ≤ L)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    (11 : ℕ) ^ e < (244 * C) ^ 2 * 2 ^ (a + b + b) * 11 ^ (2 * L) := by
  have hJDvd := eleven_power_dvd_other_correction hs hA he hRaw hR
  have hAF : A * F ≤ C := calc
    _ ≤ A * F * D := Nat.le_mul_of_pos_right _ hD
    _ = A * D * F := Nat.mul_right_comm _ _ _
    _ ≤ C := hCap
  have hj : (11 : ℕ) ^ j ≤ (244 * C) * 2 ^ b * 11 ^ k := calc
    _ ≤ 123 + 244 * A * s := Nat.le_of_dvd (Nat.add_pos_left (by decide : 0 < 123) _) hJDvd
    _ ≤ 244 * A * (s + 1) := (correction_lt_full_successor hA).le
    _ = 244 * (A * F) * 2 ^ b * 11 ^ k := by rw [hS]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 244 hAF))
  have hEleven : (11 : ℕ) ^ j * 11 ^ k ≤ (244 * C) * 2 ^ b * 11 ^ (2 * k) := calc
    _ ≤ (244 * C) * 2 ^ b * 11 ^ k * 11 ^ k := Nat.mul_le_mul_right _ hj
    _ = _ := by rw [two_mul k, pow_add (11 : ℕ) k k, Nat.mul_assoc]
  calc
    (11 : ℕ) ^ e < 244 * A * r * s := by
      rw [hRaw]
      exact Nat.lt_add_of_pos_right (by decide)
    _ ≤ 244 * A * (r + 1) * (s + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ r)) (Nat.le_succ s)
    _ = 244 * (A * D * F) * 2 ^ (a + b) * (11 ^ j * 11 ^ k) := by
      rw [hR, hS, pow_add (2 : ℕ) a b]
      ac_rfl
    _ ≤ (244 * C) * 2 ^ (a + b) * ((244 * C) * 2 ^ b * 11 ^ (2 * k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 244 hCap)) hEleven
    _ = (244 * C) ^ 2 * 2 ^ (a + b + b) * 11 ^ (2 * k) := by
      rw [pow_two (244 * C), pow_add (2 : ℕ) (a + b) b]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hk))

private theorem low_leaf_weight_cut :
    (244 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (36807 + 1709) * 11 ^ (2 * 490) ≤ 11 ^ 13094 := by
  decide +kernel

private theorem binary_mass_of_low_second {a b e : ℕ} (heLo : 13094 ≤ e) (hb : b ≤ 1709)
    (hPower : (11 : ℕ) ^ e < (244 * 10 ^ 508) ^ 2 * 2 ^ (a + b + b) * 11 ^ (2 * 490)) :
    36808 ≤ a + b := by
  by_contra h
  have hExp : a + b + b ≤ 36807 + 1709 := by omega
  have hUpper :
      (244 * (10 : ℕ) ^ 508) ^ 2 * 2 ^ (a + b + b) * 11 ^ (2 * 490) ≤
        (244 * 10 ^ 508) ^ 2 * 2 ^ (36807 + 1709) * 11 ^ (2 * 490) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.zero_lt_two hExp))
  exact hPower.not_ge (hUpper.trans (low_leaf_weight_cut.trans
    (Nat.pow_le_pow_right (by decide) heLo)))

/-- At least one direct leaf has small eleven weight. If that leaf also has
small binary weight, the two leaves have a large total binary weight. -/
theorem two_direct_nonseeds_eleven_low_leaf_weights {e r s a b j k A D F : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508) (heLo : 13094 ≤ e)
    (hRaw : 244 * A * r * s = 11 ^ e + 123)
    (hR : r + 1 = 2 ^ a * 11 ^ j * D) (hS : s + 1 = 2 ^ b * 11 ^ k * F) :
    (j ≤ 490 ∨ k ≤ 490) ∧ (b ≤ 1709 → k ≤ 490 → 36808 ≤ a + b) ∧
      (a ≤ 1709 → j ≤ 490 → 36808 ≤ a + b) := by
  have he : 1 ≤ e := (by decide : 1 ≤ 13094).trans heLo
  refine ⟨?_, ?_, ?_⟩
  · by_cases hj : j ≤ 490
    · exact Or.inl hj
    apply Or.inr
    by_contra hk
    have hJDvd := eleven_power_dvd_other_correction hs hA he hRaw hR
    have hDvdCorrection : (11 : ℕ) ^ 491 ∣ 123 + 244 * A * s :=
      (pow_dvd_pow 11 (show 491 ≤ j by omega)).trans hJDvd
    have hDvdSuccessor : (11 : ℕ) ^ 491 ∣ 244 * A * (s + 1) :=
      ((pow_dvd_pow 11 (show 491 ≤ k by omega)).trans (eleven_power_dvd_successor hS)).mul_left (244 * A)
    have hSubtract : 244 * A * (s + 1) - (123 + 244 * A * s) = 244 * A - 123 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 123 (244 * A * s), Nat.add_sub_add_left]
    have hDvd := Nat.dvd_sub hDvdSuccessor hDvdCorrection
    rw [hSubtract] at hDvd
    have hPos : 0 < 244 * A - 123 := Nat.sub_pos_of_lt
      ((by decide : 123 < 244 * (1 : ℕ)).trans_le (Nat.mul_le_mul_left 244 (Nat.succ_le_of_lt hA)))
    have hACap := (Nat.le_mul_of_pos_right A hD).trans ((Nat.le_mul_of_pos_right (A * D) hF).trans hCap)
    have hBad : (11 : ℕ) ^ 491 ≤ 244 * 10 ^ 508 := calc
      _ ≤ 244 * A - 123 := Nat.le_of_dvd hPos hDvd
      _ ≤ 244 * A := Nat.sub_le _ _
      _ ≤ _ := Nat.mul_le_mul_left 244 hACap
    exact near_correction_lt_eleven_pow_491.not_ge hBad
  · intro hb hk
    exact binary_mass_of_low_second heLo hb
      (two_direct_nonseeds_eleven_power_lt_of_low_second hs hA hD hCap he hk hRaw hR hS)
  · intro ha hj
    have hRawSwap : 244 * A * s * r = 11 ^ e + 123 := by
      rwa [Nat.mul_right_comm (244 * A) s r]
    have hCapSwap : A * F * D ≤ 10 ^ 508 := by rwa [Nat.mul_right_comm A F D]
    simpa only [Nat.add_comm b a] using
      binary_mass_of_low_second heLo ha
        (two_direct_nonseeds_eleven_power_lt_of_low_second hr hA hF hCapSwap he hj hRawSwap hS hR)

#print axioms two_direct_nonseeds_eleven_power_lt_of_low_second
#print axioms two_direct_nonseeds_eleven_low_leaf_weights

end OMA.Erdos1052Z11NineDirectElevenLowLeafArithmetic
