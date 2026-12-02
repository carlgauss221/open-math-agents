import Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
import Erdos1052Z11NineOneNonseedSmallCofactorCongruence
import Erdos1052Z11NineOneNonseedTwoElevenResidues
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NineOneNonseedSmallCofactorArithmetic

open private terminal_eleven_weight_floor terminal_eleven_divides_shifted_nonseed
  nonseed_gives_small_congruence from Erdos1052Z11NineOneNonseedHighTwoElevenArithmetic
open OMA.Erdos1052Z11NineOneNonseedTwoElevenResidues (nine_one_nonseed_two_eleven_upper_gap)
open OMA.Erdos1052Z11NineOneNonseedSmallCofactorCongruence
  (nine_one_nonseed_small_cofactor_no_congruence)

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 7500

/-- A small joint cofactor excludes the two eleven factors in the indicated
binary successor range. -/
theorem one_nonseed_two_eleven_excluded_small_cofactor {e r y z A D F w k l : ℕ}
    (hr : 0 < r) (hA : 0 < A) (hD : 0 < D) (hF : 0 < F)
    (hCap : A * D * F ≤ 2 ^ 638) (hwLo : 3559 ≤ w) (hwHi : w ≤ 8313)
    (hke : k ≤ e) (heHi : e ≤ 379078) (he4 : e % 4 = 2)
    (hRaw : 122 * (y * z) = 1 + 11 ^ e)
    (hy : y + 1 = 242 * A * r) (hz : z + 1 = 2 * 11 ^ k * D)
    (hR : r + 1 = 2 ^ w * 11 ^ l * F) : False := by
  have hAD : A * D ≤ 2 ^ 638 := (Nat.le_mul_of_pos_right _ hF).trans hCap
  have hGap : (11 : ℕ) ^ e % 2 ^ 3500 + (1 + 59292 * 2 ^ 638 * 11 ^ 780) < 2 ^ 3500 :=
    (Nat.add_le_add_left (by decide +kernel : 1 + 59292 * (2 : ℕ) ^ 638 * 11 ^ 780 ≤ 10 ^ 1026) _).trans_lt
      (nine_one_nonseed_two_eleven_upper_gap heHi he4)
  have hk : 781 ≤ k :=
    terminal_eleven_weight_floor hA hAD (show 3500 ≤ w by omega) hRaw hy hz hR hGap
  have hDvd := terminal_eleven_divides_shifted_nonseed hA hr (show 2 ≤ k by omega) hke hRaw hy hz
  obtain ⟨x, y, hxPos, hxCap, hyPos, hyCap, hMod⟩ :=
    nonseed_gives_small_congruence (cutoff := 187) (modExp := 500) (cap := 2 ^ 647)
      hr hA hD hF hCap (by decide +kernel) (by decide +kernel) (by omega) hDvd hR
  exact nine_one_nonseed_small_cofactor_no_congruence hwLo hwHi hxPos hxCap hyPos hyCap hMod

#print axioms one_nonseed_two_eleven_excluded_small_cofactor

end OMA.Erdos1052Z11NineOneNonseedSmallCofactorArithmetic
