import Erdos1052Z11NearModuloTraversal
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem squareFirstNearHeads4Row0Fourth8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 (nearPrefixProducts 57541523965341613 25364273089539473407 [111400390403704158943,3011361496229313396223,8439961874473915773151])).drop 8).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (111400390403704158943,3011361496229313396223,8439961874473915773151)) = true := by
  decide +kernel

theorem squareFirstNearHeads4Row0Fourth9 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 8439961874473915773151 (nearPrefixProducts 57541523965341613 25364273089539473407 [111400390403704158943,3011361496229313396223,8439961874473915773151])).drop 9).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (111400390403704158943,3011361496229313396223,8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
