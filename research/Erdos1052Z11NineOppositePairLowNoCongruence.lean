import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart00
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart01
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart02
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart03
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart04
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart05
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart06
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart07
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart08
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart09
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart10
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart11
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart12
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart13
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart14
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart15
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart16
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart17
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart18
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart19
import Erdos1052Z11NineOppositePairLowNoCongruenceDataPart20

namespace OMA.Erdos1052Z11NineOppositePairLowNoCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (no_congruence_of_checked_band)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- The checked bands exclude the bounded congruence in the K = 653 case. -/
theorem nine_opposite_pair_no_congruence_653 {l w x v : ℕ}
    (hl : l < 312) (hLo : 3362 ≤ w) (hHi : w ≤ 8737)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 1068)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 1068 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (653 - 2 - l)]) : False := by
  have hwStop : w < 8738 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 14
  · exact no_congruence_of_checked_band checked653_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 29
  · exact no_congruence_of_checked_band checked653_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 44
  · exact no_congruence_of_checked_band checked653_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 59
  · exact no_congruence_of_checked_band checked653_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 74
  · exact no_congruence_of_checked_band checked653_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 89
  · exact no_congruence_of_checked_band checked653_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 104
  · exact no_congruence_of_checked_band checked653_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 119
  · exact no_congruence_of_checked_band checked653_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 134
  · exact no_congruence_of_checked_band checked653_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 149
  · exact no_congruence_of_checked_band checked653_09 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 164
  · exact no_congruence_of_checked_band checked653_10 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 179
  · exact no_congruence_of_checked_band checked653_11 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 194
  · exact no_congruence_of_checked_band checked653_12 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 209
  · exact no_congruence_of_checked_band checked653_13 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 224
  · exact no_congruence_of_checked_band checked653_14 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 239
  · exact no_congruence_of_checked_band checked653_15 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 254
  · exact no_congruence_of_checked_band checked653_16 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 269
  · exact no_congruence_of_checked_band checked653_17 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 284
  · exact no_congruence_of_checked_band checked653_18 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 298
  · exact no_congruence_of_checked_band checked653_19 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked653_20 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_opposite_pair_no_congruence_653

end OMA.Erdos1052Z11NineOppositePairLowNoCongruence
