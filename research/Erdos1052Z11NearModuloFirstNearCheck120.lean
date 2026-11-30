import Erdos1052Z11NearModuloFirstNearCheck119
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

theorem squareFirstNearHeads101Row1Complete :
    thresholdHeadCheck 57541523965341613 25364273089539473407 (177917354031751407391,421232720687428272127,1729323243444820508671) = true := by
  decide +kernel

theorem squareFirstNearHeads101Checked :
    squareFirstNearHeads101.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  simp only [squareFirstNearHeads101, List.all_cons, List.all_nil, squareFirstNearHeads101Row0Complete, squareFirstNearHeads101Row1Complete, Bool.and_self]

theorem squareFirstNearHeads102Checked :
    squareFirstNearHeads102.all (thresholdHeadCheck 57541523965341613 25364273089539473407) = true := by
  decide +kernel

theorem squareFirstNearHeads103Row0Fourth0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,487300670404803166207,574669824898593973831])).drop 0).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,574669824898593973831)) = true := by
  decide +kernel

theorem squareFirstNearHeads103Row0Fourth1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 487300670404803166207 574669824898593973831 (nearPrefixProducts 57541523965341613 25364273089539473407 [177917354031751407391,487300670404803166207,574669824898593973831])).drop 1).take 1).all (thresholdHeadFourthCheck 57541523965341613 25364273089539473407 (177917354031751407391,487300670404803166207,574669824898593973831)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearSquareNumerics
