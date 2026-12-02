import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedTwoElevenResidues
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenCleanTripleArithmetic

open private terminal_eleven_weight_floor terminal_eleven_divides_shifted_nonseed
  nonseed_gives_small_congruence from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic

open OMA.Erdos1052Z11NineOneNonseedTwoElevenArithmetic (two_eleven_supplier_weights_of_upper_gap)
open OMA.Erdos1052Z11NineOneNonseedTwoElevenResidues (nine_one_nonseed_two_eleven_upper_gap)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4000

/-- A small joint cofactor and the upper residue gap force a congruence
in the range of the small-coefficient modular exclusion. -/
theorem two_eleven_clean_triple_arithmetic {e r y z A D F w j k l : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 2 ^ 874) (hwLo : 3721 ≤ w) (hwHi : w ≤ 11318)
    (hje : j ≤ e) (hke : k ≤ e) (hjWeight : j = padicValNat 11 (y + 1))
    (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 2 * 11 ^ j * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 3721 + 2 ^ 3705 < 2 ^ 3721)
    (hNoCong : ∀ {b x v : ℕ}, 3721 ≤ b → b ≤ 11318 →
      0 < x → x ≤ 2 ^ 882 → 0 < v → v ≤ 2 ^ 882 →
      x * 2 ^ b ≡ v [MOD 11 ^ 557] → False) : False := by
  have hAD : A * D ≤ 2 ^ 874 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hOrientCap : A * D ≤ 10 ^ 508 :=
    hAD.trans (by decide +kernel : (2 : ℕ) ^ 874 ≤ 10 ^ 508)
  have hRDvd : (2 : ℕ) ^ 3500 ∣ r + 1 := by
    rw [hR]
    exact ((pow_dvd_pow 2 (show 3500 ≤ w by omega)).mul_right _).mul_right _
  obtain ⟨_, hySquare, hyCube⟩ :=
    two_eleven_supplier_weights_of_upper_gap hA hOrientCap hje hke hRaw hy hz hRDvd
      (nine_one_nonseed_two_eleven_upper_gap heHi he4)
  have h11 : (11 : ℕ) ≠ 1 := by decide
  have hjLo : 2 ≤ j := hjWeight.symm ▸
    (Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mp hySquare
  have hjHi : ¬ 3 ≤ j := fun h => hyCube
    ((Nat.pow_dvd_iff_le_padicValNat h11 (Nat.succ_ne_zero y)).mpr (hjWeight ▸ h))
  have hjTwo : j = 2 := by omega
  have hy' : y + 1 = 242 * A * r := by
    rw [hy, hjTwo, show (2 : ℕ) * 11 ^ (2 : ℕ) = 242 by decide +kernel]
  have hCorrection : 1 + 59292 * (2 : ℕ) ^ 874 * 11 ^ 813 ≤ 2 ^ 3705 := by
    decide +kernel
  have hGap' : (11 : ℕ) ^ e % 2 ^ 3721 + (1 + 59292 * 2 ^ 874 * 11 ^ 813) < 2 ^ 3721 :=
    (Nat.add_le_add_left hCorrection _).trans_lt hGap
  have hk : 814 ≤ k := terminal_eleven_weight_floor hA hAD hwLo hRaw hy' hz hR hGap'
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hr (show 2 ≤ k by omega) hke hRaw hy' hz
  obtain ⟨x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
    nonseed_gives_small_congruence (cutoff := 255) (modExp := 557) (cap := 2 ^ 882)
      hr hA hD hF hCap (by decide +kernel) (by decide +kernel) hk hDvd hR
  exact hNoCong hwLo hwHi hxPos hxCap hvPos hvCap hMod

#print axioms two_eleven_clean_triple_arithmetic

end OMA.Erdos1052Z11NineTwoElevenCleanTripleArithmetic
