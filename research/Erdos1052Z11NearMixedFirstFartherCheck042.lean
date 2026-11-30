import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem modularFirstFartherHeads97Row0Fourth3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,111400390403704158943,177917354031751407391])).drop 3).take 2).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,111400390403704158943,177917354031751407391)) = true := by
  decide +kernel

theorem modularFirstFartherHeads97Row0Fourth4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 104485412229994807747 111400390403704158943 177917354031751407391 (nearPrefixProducts 57541523965341613 40509232342592651263 [104485412229994807747,111400390403704158943,177917354031751407391])).drop 5).take 1).all (thresholdHeadFourthCheck 57541523965341613 40509232342592651263 (104485412229994807747,111400390403704158943,177917354031751407391)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
