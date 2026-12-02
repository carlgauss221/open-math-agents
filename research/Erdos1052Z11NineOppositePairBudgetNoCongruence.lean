import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Erdos1052Z11NineOppositePairBudgetNoCongruenceData678Part00
import Erdos1052Z11NineOppositePairBudgetNoCongruenceData678Part01
import Erdos1052Z11NineOppositePairBudgetNoCongruenceData678Part02
import Erdos1052Z11NineOppositePairBudgetNoCongruenceData814Part00

namespace OMA.Erdos1052Z11NineOppositePairBudgetNoCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (no_congruence_of_checked_band)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 20000

/-- The checked bands exclude the bounded congruence in the K = 678 case. -/
theorem nine_opposite_pair_no_congruence_678 {l w x v : ℕ}
    (hl : l < 307) (hLo : 3430 ≤ w) (hHi : w ≤ 8929)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 1052)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 1052 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (678 - 2 - l)]) : False := by
  have hwStop : w < 8930 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 30
  · exact no_congruence_of_checked_band checked678_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 61
  · exact no_congruence_of_checked_band checked678_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 92
  · exact no_congruence_of_checked_band checked678_02 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 123
  · exact no_congruence_of_checked_band checked678_03 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 154
  · exact no_congruence_of_checked_band checked678_04 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 185
  · exact no_congruence_of_checked_band checked678_05 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 216
  · exact no_congruence_of_checked_band checked678_06 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 247
  · exact no_congruence_of_checked_band checked678_07 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 278
  · exact no_congruence_of_checked_band checked678_08 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked678_09 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_opposite_pair_no_congruence_678

/-- The checked bands exclude the bounded congruence in the K = 814 case. -/
theorem nine_opposite_pair_no_congruence_814 {l w x v : ℕ}
    (hl : l < 294) (hLo : 3854 ≤ w) (hHi : w ≤ 16369)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 1008)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 1008 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (814 - 2 - l)]) : False := by
  have hwStop : w < 16370 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 95
  · exact no_congruence_of_checked_band checked814_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 195
  · exact no_congruence_of_checked_band checked814_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked814_02 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_opposite_pair_no_congruence_814

end OMA.Erdos1052Z11NineOppositePairBudgetNoCongruence
