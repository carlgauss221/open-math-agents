import Erdos1052Z11NineTwoElevenAsymArithmetic
import Erdos1052Z11NineTwoElevenTwoNonseedHighArithmetic
import Erdos1052Z11NineTwoElevenGap7226

namespace OMA.Erdos1052Z11NineTwoElevenDirectIdleHigh

open OMA.Erdos1052Z11NineTwoElevenAsymArithmetic (two_eleven_supplier_weights_of_gap)
open OMA.Erdos1052Z11NineTwoElevenTwoNonseedHighArithmetic (two_eleven_two_nonseed_high_arithmetic)
open OMA.Erdos1052Z11NineTwoElevenGap7226 (nine_two_eleven_upper_gap_7226)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 7500

/-- Any factor left after extracting the full binary power is odd. -/
theorem ordinary_cofactor_odd_of_exact_binary_weight {u v F : ℕ} (hu : u ≠ 0)
    (hForm : u = (2 : ℕ) ^ (padicValNat 2 u) * v * F) : Odd F := by
  by_contra hNotOdd
  rw [Nat.odd_iff] at hNotOdd
  have hEven : (2 : ℕ) ∣ F := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  let a := padicValNat 2 u
  have hForm' : u = (2 : ℕ) ^ a * v * F := hForm
  have hPow : (2 : ℕ) ^ (a + 1) ∣ u := by
    obtain ⟨q, hF⟩ := hEven
    refine ⟨v * q, ?_⟩
    rw [hForm', hF, pow_succ]
    ring
  have hTooLarge : a + 1 ≤ a :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) hu).mp hPow
  omega

/-- A large binary weight at a direct eleven successor contradicts the
cofactor bound when the other eleven factor is idle. -/
theorem two_eleven_direct_idle_high_impossible {e r y z A D F w j k l : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508 - 1) (hwLo : 7226 ≤ w) (hwHi : w ≤ 213670)
    (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hje : j ≤ e) (hke : k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F) : False := by
  have hAD : A * D ≤ 10 ^ 508 - 1 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hRDvd : (2 : ℕ) ^ 7226 ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 hwLo).mul_right _).mul_right _
  have hGap := nine_two_eleven_upper_gap_7226 heHi he4
  obtain ⟨_, hySquare, hyCube⟩ :=
    two_eleven_supplier_weights_of_gap hA hAD hje hke hRaw hy hz hRDvd (by decide +kernel) hGap
  have h11 : (11 : ℕ) ≠ 1 := by decide
  have hjLo : 2 ≤ j := hjWeight.symm ▸
    (Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mp hySquare
  have hjHi : ¬ 3 ≤ j := fun h => hyCube
    ((Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mpr (hjWeight ▸ h))
  have hjTwo : j = 2 := by omega
  have hy' : y + 1 = 242 * A * r := by
    rw [hy, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide +kernel]
  exact two_eleven_two_nonseed_high_arithmetic hr hA hD hF hCap hwLo hwHi hke hRaw hy' hz hR hGap

#print axioms ordinary_cofactor_odd_of_exact_binary_weight
#print axioms two_eleven_direct_idle_high_impossible

end OMA.Erdos1052Z11NineTwoElevenDirectIdleHigh
