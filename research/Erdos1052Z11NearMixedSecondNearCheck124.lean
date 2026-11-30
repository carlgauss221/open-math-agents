import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareSecondNearHeads

namespace OMA.Erdos1052Z11NearSquareNumerics

open OMA.Erdos1052Z11NearSquareEarlyTraversal (squareHeads squareFourthChoices squareFifthChoices)
open OMA.Erdos1052Z11NearModuloTraversal
  (thresholdProfileCheck thresholdHeadCheck thresholdHeadFourthCheck thresholdAtFifth thresholdAtFourth)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem modularSecondNearHeads157Checked :
    squareSecondNearHeads157.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel

theorem modularSecondNearHeads158Checked :
    squareSecondNearHeads158.all (thresholdHeadCheck 57541523968855453 25364273089539473407) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
