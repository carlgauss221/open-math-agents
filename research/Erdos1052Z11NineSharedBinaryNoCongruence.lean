import Erdos1052Z11NineTwoElevenAsymCongruenceSupport
import Erdos1052Z11NineSharedBinaryNoCongruenceData296Part00
import Erdos1052Z11NineSharedBinaryNoCongruenceData401Part00

namespace OMA.Erdos1052Z11NineSharedBinaryNoCongruence

open OMA.Erdos1052Z11NineTwoElevenAsymCongruenceSupport (no_congruence_of_checked_band)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 10000

/-- The checked bands exclude the bounded congruence in the K = 296 case. -/
theorem nine_shared_binary_no_congruence_296 {l w x v : ℕ}
    (hl : l < 111) (hLo : 1430 ≤ w) (hHi : w ≤ 5013)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 375)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 375 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (296 - 2 - l)]) : False := by
  have hwStop : w < 5014 := Nat.lt_succ_of_le hHi
  by_cases hBand : l ≤ 35
  · exact no_congruence_of_checked_band checked296_00 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  by_cases hBand : l ≤ 75
  · exact no_congruence_of_checked_band checked296_01 (by omega) hBand hLo hwStop
      hxPos hxCap hvPos hvCap hMod
  exact no_congruence_of_checked_band checked296_02 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_shared_binary_no_congruence_296

/-- The checked bands exclude the bounded congruence in the K = 401 case. -/
theorem nine_shared_binary_no_congruence_401 {l w x v : ℕ}
    (hl : l < 76) (hLo : 1670 ≤ w) (hHi : w ≤ 7921)
    (hxPos : 0 < x) (hxCap : x ≤ 244 * 2 ^ 253)
    (hvPos : 0 < v) (hvCap : v ≤ (244 * 2 ^ 253 + 1) / 11 ^ l)
    (hMod : x * (2 : ℕ) ^ w ≡ v [MOD 11 ^ (401 - 2 - l)]) : False := by
  have hwStop : w < 7922 := Nat.lt_succ_of_le hHi
  exact no_congruence_of_checked_band checked401_00 (by omega) (by omega) hLo hwStop
      hxPos hxCap hvPos hvCap hMod

#print axioms nine_shared_binary_no_congruence_401

end OMA.Erdos1052Z11NineSharedBinaryNoCongruence
