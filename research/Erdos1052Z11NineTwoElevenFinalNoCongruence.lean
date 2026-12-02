import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData532Part00
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData532Part01
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData532Part02
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData532Part03
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData534Part00
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData534Part01
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData534Part02
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData534Part03
import Erdos1052Z11NineTwoElevenFinalNoCongruenceData554Part00

namespace OMA.Erdos1052Z11NineTwoElevenFinalNoCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (no_congruence_of_checked_band)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- The checked bands exclude the bounded congruence in the K = 532 case. -/
theorem nine_two_eleven_final_no_congruence_532 {l w x v : ℕ}
    (hl : l < 253) (hLo : 2742 ≤ w) (hHi : w ≤ 4928)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 867)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 867 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (532 - 2 - l)]) : False := by
  have hwStop : w < 4929 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 12
  · exact no_congruence_of_checked_band checked532_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 26
  · exact no_congruence_of_checked_band checked532_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 39
  · exact no_congruence_of_checked_band checked532_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 51
  · exact no_congruence_of_checked_band checked532_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 64
  · exact no_congruence_of_checked_band checked532_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 77
  · exact no_congruence_of_checked_band checked532_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 90
  · exact no_congruence_of_checked_band checked532_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 103
  · exact no_congruence_of_checked_band checked532_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 117
  · exact no_congruence_of_checked_band checked532_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 129
  · exact no_congruence_of_checked_band checked532_09 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 142
  · exact no_congruence_of_checked_band checked532_10 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 155
  · exact no_congruence_of_checked_band checked532_11 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 168
  · exact no_congruence_of_checked_band checked532_12 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 182
  · exact no_congruence_of_checked_band checked532_13 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 194
  · exact no_congruence_of_checked_band checked532_14 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 207
  · exact no_congruence_of_checked_band checked532_15 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 220
  · exact no_congruence_of_checked_band checked532_16 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 233
  · exact no_congruence_of_checked_band checked532_17 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 243
  · exact no_congruence_of_checked_band checked532_18 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked532_19 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_two_eleven_final_no_congruence_532

/-- The checked bands exclude the bounded congruence in the K = 534 case. -/
theorem nine_two_eleven_final_no_congruence_534 {l w x v : ℕ}
    (hl : l < 253) (hLo : 2745 ≤ w) (hHi : w ≤ 4932)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 866)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 866 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (534 - 2 - l)]) : False := by
  have hwStop : w < 4933 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 14
  · exact no_congruence_of_checked_band checked534_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 29
  · exact no_congruence_of_checked_band checked534_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 43
  · exact no_congruence_of_checked_band checked534_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 59
  · exact no_congruence_of_checked_band checked534_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 74
  · exact no_congruence_of_checked_band checked534_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 89
  · exact no_congruence_of_checked_band checked534_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 104
  · exact no_congruence_of_checked_band checked534_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 119
  · exact no_congruence_of_checked_band checked534_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 134
  · exact no_congruence_of_checked_band checked534_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 150
  · exact no_congruence_of_checked_band checked534_09 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 164
  · exact no_congruence_of_checked_band checked534_10 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 179
  · exact no_congruence_of_checked_band checked534_11 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 194
  · exact no_congruence_of_checked_band checked534_12 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 209
  · exact no_congruence_of_checked_band checked534_13 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 223
  · exact no_congruence_of_checked_band checked534_14 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 238
  · exact no_congruence_of_checked_band checked534_15 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked534_16 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_two_eleven_final_no_congruence_534

/-- The checked bands exclude the bounded congruence in the K = 554 case. -/
theorem nine_two_eleven_final_no_congruence_554 {l w x v : ℕ}
    (hl : l < 250) (hLo : 2805 ≤ w) (hHi : w ≤ 5012)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 855)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 855 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (554 - 2 - l)]) : False := by
  have hwStop : w < 5013 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 24
  · exact no_congruence_of_checked_band checked554_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 49
  · exact no_congruence_of_checked_band checked554_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 74
  · exact no_congruence_of_checked_band checked554_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 99
  · exact no_congruence_of_checked_band checked554_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 124
  · exact no_congruence_of_checked_band checked554_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 149
  · exact no_congruence_of_checked_band checked554_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 174
  · exact no_congruence_of_checked_band checked554_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 199
  · exact no_congruence_of_checked_band checked554_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 224
  · exact no_congruence_of_checked_band checked554_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked554_09 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_two_eleven_final_no_congruence_554

end OMA.Erdos1052Z11NineTwoElevenFinalNoCongruence
