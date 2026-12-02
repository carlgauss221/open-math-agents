import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Erdos1052Z11NineTwoElevenAsymNoCongruenceData599Part00
import Erdos1052Z11NineTwoElevenAsymNoCongruenceData599Part01
import Erdos1052Z11NineTwoElevenAsymNoCongruenceData599Part02
import Erdos1052Z11NineTwoElevenAsymNoCongruenceData599Part03
import Erdos1052Z11NineTwoElevenAsymNoCongruenceData599Part04
import Erdos1052Z11NineTwoElevenAsymNoCongruenceData637Part00

namespace OMA.Erdos1052Z11NineTwoElevenAsymNoCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (no_congruence_of_checked_band)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- The checked bands exclude the bounded congruence in the K = 599 case. -/
theorem nine_two_eleven_asym_no_congruence_599 {l w x v : ℕ}
    (hl : l < 285) (hLo : 3082 ≤ w) (hHi : w ≤ 5408)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 978)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 978 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (599 - 2 - l)]) : False := by
  have hwStop : w < 5409 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 13
  · exact no_congruence_of_checked_band checked599_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 29
  · exact no_congruence_of_checked_band checked599_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 44
  · exact no_congruence_of_checked_band checked599_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 58
  · exact no_congruence_of_checked_band checked599_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 74
  · exact no_congruence_of_checked_band checked599_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 89
  · exact no_congruence_of_checked_band checked599_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 104
  · exact no_congruence_of_checked_band checked599_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 119
  · exact no_congruence_of_checked_band checked599_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 134
  · exact no_congruence_of_checked_band checked599_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 148
  · exact no_congruence_of_checked_band checked599_09 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 164
  · exact no_congruence_of_checked_band checked599_10 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 179
  · exact no_congruence_of_checked_band checked599_11 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 194
  · exact no_congruence_of_checked_band checked599_12 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 209
  · exact no_congruence_of_checked_band checked599_13 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 224
  · exact no_congruence_of_checked_band checked599_14 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 239
  · exact no_congruence_of_checked_band checked599_15 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 254
  · exact no_congruence_of_checked_band checked599_16 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 269
  · exact no_congruence_of_checked_band checked599_17 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked599_18 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_two_eleven_asym_no_congruence_599

/-- The checked bands exclude the bounded congruence in the K = 637 case. -/
theorem nine_two_eleven_asym_no_congruence_637 {l w x v : ℕ}
    (hl : l < 280) (hLo : 3193 ≤ w) (hHi : w ≤ 6128)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 959)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 959 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (637 - 2 - l)]) : False := by
  have hwStop : w < 6129 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 39
  · exact no_congruence_of_checked_band checked637_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 79
  · exact no_congruence_of_checked_band checked637_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 119
  · exact no_congruence_of_checked_band checked637_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 159
  · exact no_congruence_of_checked_band checked637_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 199
  · exact no_congruence_of_checked_band checked637_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 239
  · exact no_congruence_of_checked_band checked637_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked637_06 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_two_eleven_asym_no_congruence_637

end OMA.Erdos1052Z11NineTwoElevenAsymNoCongruence
