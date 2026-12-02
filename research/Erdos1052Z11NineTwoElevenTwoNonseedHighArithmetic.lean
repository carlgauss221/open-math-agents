import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedLowBinaryCongruence
import Erdos1052Z11NineDirectElevenNoSmallElevenCongruence
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineTwoElevenTwoNonseedHighArithmetic

open private terminal_eleven_weight_floor terminal_eleven_divides_shifted_nonseed
  nonseed_gives_small_congruence from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
open OMA.Erdos1052Z11NineOneNonseedLowBinaryCongruence (nine_one_nonseed_low_binary_no_congruence)
open OMA.Erdos1052Z11NineDirectElevenNoSmallElevenCongruence (direct_eleven_no_small_congruence)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 7500

/-- The residue gap forces a high eleven weight for the idle factor.
The resulting congruence contradicts the binary weight of the supplied nonseed. -/
theorem two_eleven_two_nonseed_high_arithmetic {e r y z A D F w k l : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 10 ^ 508 - 1) (hwLo : 7226 ≤ w) (hwHi : w ≤ 213670)
    (hke : k ≤ e) (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 242 * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F)
    (hGap : (11 : ℕ) ^ e % 2 ^ 7226 + 2 ^ 7211 < 2 ^ 7226) : False := by
  have hAD : A * D ≤ 10 ^ 508 - 1 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hCorrection : 1 + 59292 * ((10 : ℕ) ^ 508 - 1) * 11 ^ 1592 ≤ 2 ^ 7211 := by
    decide +kernel
  have hGap' : (11 : ℕ) ^ e % 2 ^ 7226 + (1 + 59292 * (10 ^ 508 - 1) * 11 ^ 1592) < 2 ^ 7226 :=
    (Nat.add_le_add_left hCorrection _).trans_lt hGap
  have hk : 1593 ≤ k := terminal_eleven_weight_floor hA hAD hwLo hRaw hy hz hR hGap'
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hr (show 2 ≤ k by omega) hke hRaw hy hz
  obtain ⟨x, v, hxPos, hxCap, hvPos, hvCap, hMod⟩ :=
    nonseed_gives_small_congruence (cutoff := 491) (modExp := 1100) (cap := 244 * 10 ^ 508)
      hr hA hD hF hCap (by decide +kernel) (by decide +kernel) hk hDvd hR
  by_cases hLow : w ≤ 18399
  · exact nine_one_nonseed_low_binary_no_congruence (by omega) hLow hxPos hxCap hvPos hvCap hMod
  · exact direct_eleven_no_small_congruence (by omega) hwHi hxPos hxCap hvPos hvCap hMod

#print axioms two_eleven_two_nonseed_high_arithmetic

end OMA.Erdos1052Z11NineTwoElevenTwoNonseedHighArithmetic
