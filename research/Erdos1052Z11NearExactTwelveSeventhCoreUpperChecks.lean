import Erdos1052Z11NearExactTwelveSeventhCoreUpperFirstNear0
import Erdos1052Z11NearExactTwelveSeventhCoreUpperFirstNear1
import Erdos1052Z11NearExactTwelveSeventhCoreUpperFirstNear2
import Erdos1052Z11NearExactTwelveSeventhCoreUpperFirstFarther0
import Erdos1052Z11NearExactTwelveSeventhCoreUpperFirstFarther1
import Erdos1052Z11NearExactTwelveSeventhCoreUpperFirstFarther2
import Erdos1052Z11NearExactTwelveSeventhCoreUpperSecondNear0
import Erdos1052Z11NearExactTwelveSeventhCoreUpperSecondNear1
import Erdos1052Z11NearExactTwelveSeventhCoreUpperSecondNear2
import Erdos1052Z11NearExactTwelveSeventhCoreUpperSecondFarther0
import Erdos1052Z11NearExactTwelveSeventhCoreUpperSecondFarther1
import Erdos1052Z11NearExactTwelveSeventhCoreUpperSecondFarther2

namespace OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512


private theorem FirstNearRows (i : ℕ) (hi : i < (upperMultiplierList 57541523965341613 25364273089539473407).length) :
    upperRowOK 57541523965341613 25364273089539473407 (upperMultiplierList 57541523965341613 25364273089539473407)[i] = true := by
  by_cases h0 : i < 5
  · exact upper_row_of_group FirstNearGroup0 hi (Nat.zero_le i) h0
  by_cases h1 : i < 10
  · exact upper_row_of_group FirstNearGroup1 hi (Nat.le_of_not_gt h0) h1
  by_cases h2 : i < 18
  · exact upper_row_of_group FirstNearGroup2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 26
  · exact upper_row_of_group FirstNearGroup3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 36
  · exact upper_row_of_group FirstNearGroup4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 49
  · exact upper_row_of_group FirstNearGroup5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 63
  · exact upper_row_of_group FirstNearGroup6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 89
  · exact upper_row_of_group FirstNearGroup7 hi (Nat.le_of_not_gt h6) h7
  exact upper_row_of_group FirstNearGroup8 hi (Nat.le_of_not_gt h7) hi


private theorem FirstFartherRows (i : ℕ) (hi : i < (upperMultiplierList 57541523965341613 40509232342592651263).length) :
    upperRowOK 57541523965341613 40509232342592651263 (upperMultiplierList 57541523965341613 40509232342592651263)[i] = true := by
  by_cases h0 : i < 5
  · exact upper_row_of_group FirstFartherGroup0 hi (Nat.zero_le i) h0
  by_cases h1 : i < 10
  · exact upper_row_of_group FirstFartherGroup1 hi (Nat.le_of_not_gt h0) h1
  by_cases h2 : i < 18
  · exact upper_row_of_group FirstFartherGroup2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 27
  · exact upper_row_of_group FirstFartherGroup3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 37
  · exact upper_row_of_group FirstFartherGroup4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 50
  · exact upper_row_of_group FirstFartherGroup5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 65
  · exact upper_row_of_group FirstFartherGroup6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 92
  · exact upper_row_of_group FirstFartherGroup7 hi (Nat.le_of_not_gt h6) h7
  exact upper_row_of_group FirstFartherGroup8 hi (Nat.le_of_not_gt h7) hi


private theorem SecondNearRows (i : ℕ) (hi : i < (upperMultiplierList 57541523968855453 25364273089539473407).length) :
    upperRowOK 57541523968855453 25364273089539473407 (upperMultiplierList 57541523968855453 25364273089539473407)[i] = true := by
  by_cases h0 : i < 5
  · exact upper_row_of_group SecondNearGroup0 hi (Nat.zero_le i) h0
  by_cases h1 : i < 10
  · exact upper_row_of_group SecondNearGroup1 hi (Nat.le_of_not_gt h0) h1
  by_cases h2 : i < 18
  · exact upper_row_of_group SecondNearGroup2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 27
  · exact upper_row_of_group SecondNearGroup3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 37
  · exact upper_row_of_group SecondNearGroup4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 50
  · exact upper_row_of_group SecondNearGroup5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 65
  · exact upper_row_of_group SecondNearGroup6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 93
  · exact upper_row_of_group SecondNearGroup7 hi (Nat.le_of_not_gt h6) h7
  exact upper_row_of_group SecondNearGroup8 hi (Nat.le_of_not_gt h7) hi


private theorem SecondFartherRows (i : ℕ) (hi : i < (upperMultiplierList 57541523968855453 40509232342592651263).length) :
    upperRowOK 57541523968855453 40509232342592651263 (upperMultiplierList 57541523968855453 40509232342592651263)[i] = true := by
  by_cases h0 : i < 5
  · exact upper_row_of_group SecondFartherGroup0 hi (Nat.zero_le i) h0
  by_cases h1 : i < 10
  · exact upper_row_of_group SecondFartherGroup1 hi (Nat.le_of_not_gt h0) h1
  by_cases h2 : i < 18
  · exact upper_row_of_group SecondFartherGroup2 hi (Nat.le_of_not_gt h1) h2
  by_cases h3 : i < 28
  · exact upper_row_of_group SecondFartherGroup3 hi (Nat.le_of_not_gt h2) h3
  by_cases h4 : i < 37
  · exact upper_row_of_group SecondFartherGroup4 hi (Nat.le_of_not_gt h3) h4
  by_cases h5 : i < 50
  · exact upper_row_of_group SecondFartherGroup5 hi (Nat.le_of_not_gt h4) h5
  by_cases h6 : i < 65
  · exact upper_row_of_group SecondFartherGroup6 hi (Nat.le_of_not_gt h5) h6
  by_cases h7 : i < 92
  · exact upper_row_of_group SecondFartherGroup7 hi (Nat.le_of_not_gt h6) h7
  exact upper_row_of_group SecondFartherGroup8 hi (Nat.le_of_not_gt h7) hi

theorem upper_core_list_mem {b c d x : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hd : d ∈ upperMultiplierList b c) (hx : x ∈ upperCoreSievedRow d) :
    x ∈ upperCoreList b c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hRow : upperRowOK b c (upperMultiplierList b c)[i] = true := by
    simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact FirstNearRows i hi
    · exact FirstFartherRows i hi
    · exact SecondNearRows i hi
    · exact SecondFartherRows i hi
  exact of_decide_eq_true (List.all_eq_true.mp hRow x hx)

end OMA.Erdos1052Z11NearExactTwelveSeventhCoreCandidates
