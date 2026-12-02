import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Erdos1052Z11NineThreeElevenEarlyNoCongruenceData184Part00
import Erdos1052Z11NineThreeElevenEarlyNoCongruenceData547Part00
import Erdos1052Z11NineThreeElevenEarlyNoCongruenceData207Part00
import Erdos1052Z11NineThreeElevenEarlyNoCongruenceData614Part00
import Erdos1052Z11NineThreeElevenEarlyNoCongruenceData614Part01
import Erdos1052Z11NineThreeElevenEarlyNoCongruenceData614Part02

namespace OMA.Erdos1052Z11NineThreeElevenEarlyNoCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (no_congruence_of_checked_band)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- The checked bands exclude the bounded congruence in the K = 184 case. -/
theorem nine_three_eleven_early_no_congruence_184 {l w x v : ℕ}
    (hl : l < 62) (hLo : 2742 ≤ w) (hHi : w ≤ 5012)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 204)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 204 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (184 - 2 - l)]) : False := by
  have hwStop : w < 5013 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 28
  · exact no_congruence_of_checked_band checked184_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked184_01 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_three_eleven_early_no_congruence_184

/-- The checked bands exclude the bounded congruence in the K = 547 case. -/
theorem nine_three_eleven_early_no_congruence_547 {l w x v : ℕ}
    (hl : l < 243) (hLo : 2742 ≤ w) (hHi : w ≤ 5012)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 831)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 831 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (547 - 2 - l)]) : False := by
  have hwStop : w < 5013 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 27
  · exact no_congruence_of_checked_band checked547_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 59
  · exact no_congruence_of_checked_band checked547_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 90
  · exact no_congruence_of_checked_band checked547_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 118
  · exact no_congruence_of_checked_band checked547_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 150
  · exact no_congruence_of_checked_band checked547_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 181
  · exact no_congruence_of_checked_band checked547_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 211
  · exact no_congruence_of_checked_band checked547_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked547_07 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_three_eleven_early_no_congruence_547

/-- The checked bands exclude the bounded congruence in the K = 207 case. -/
theorem nine_three_eleven_early_no_congruence_207 {l w x v : ℕ}
    (hl : l < 76) (hLo : 3102 ≤ w) (hHi : w ≤ 7920)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 254)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 254 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (207 - 2 - l)]) : False := by
  have hwStop : w < 7921 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 24
  · exact no_congruence_of_checked_band checked207_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 50
  · exact no_congruence_of_checked_band checked207_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked207_02 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_three_eleven_early_no_congruence_207

/-- The checked bands exclude the bounded congruence in the K = 614 case. -/
theorem nine_three_eleven_early_no_congruence_614 {l w x v : ℕ}
    (hl : l < 281) (hLo : 3102 ≤ w) (hHi : w ≤ 7920)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 961)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 961 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (614 - 2 - l)]) : False := by
  have hwStop : w < 7921 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 25
  · exact no_congruence_of_checked_band checked614_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 51
  · exact no_congruence_of_checked_band checked614_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 77
  · exact no_congruence_of_checked_band checked614_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 102
  · exact no_congruence_of_checked_band checked614_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 127
  · exact no_congruence_of_checked_band checked614_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 153
  · exact no_congruence_of_checked_band checked614_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 179
  · exact no_congruence_of_checked_band checked614_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 204
  · exact no_congruence_of_checked_band checked614_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 229
  · exact no_congruence_of_checked_band checked614_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 255
  · exact no_congruence_of_checked_band checked614_09 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked614_10 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_three_eleven_early_no_congruence_614

end OMA.Erdos1052Z11NineThreeElevenEarlyNoCongruence
