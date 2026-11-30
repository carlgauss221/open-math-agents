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

theorem squareFirstNearHeads143Checked :
    squareFirstNearHeads143.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads144Checked :
    squareFirstNearHeads144.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads145Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831])).drop 0).take 2).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,314422407899058274303,574669824898593973831)) = true := by
  decide +kernel

theorem squareFirstNearHeads145Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 (nearPrefixProducts 57541523965341613 25364273089539473407 [222800780807521697791,314422407899058274303,574669824898593973831])).drop 2).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (222800780807521697791,314422407899058274303,574669824898593973831)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
