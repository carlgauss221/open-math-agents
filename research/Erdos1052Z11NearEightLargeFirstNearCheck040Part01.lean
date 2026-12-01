import Erdos1052Z11NearEightLargeFirstNearCheck040Part00
import Erdos1052Z11NearEightLargeFirstNearCheck039
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

namespace OMA.Erdos1052Z11NearEightLargePrefixTraversal

open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11NearSquareEarlyTraversal
  (squareFourthChoices squareFifthChoices squareSixthChoices)
open OMA.Erdos1052Z11NearFifthDenominatorTraversal
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open OMA.Erdos1052Z11NearExactTwelveBeforeEighth (all_of_parent_slice)
open OMA.Erdos1052Z11NearExactTwelveEighthCritical (verified_singleton_slice)

set_option maxRecDepth 45000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

theorem nearEightLargeFirstNearBlock66Head3 :
    ((squareFirstNearHeads66.drop 7).take 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock66Head4 :
    ((squareFirstNearHeads66.drop 18).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock66Tail :
    (squareFirstNearHeads66.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock66 :
    squareFirstNearHeads66.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock66Head0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeFirstNearBlock66Head1
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock66Head2
    (all_of_parent_slice (i := 7) (k := 11) nearEightLargeFirstNearBlock66Head3
    (all_of_parent_slice (i := 18) (k := 6) nearEightLargeFirstNearBlock66Head4
    (nearEightLargeFirstNearBlock66Tail)))))

theorem nearEightLargeFirstNearBlock67 :
    squareFirstNearHeads67.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock68Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 30168330516741023596543 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 30168330516741023596543 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock68Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 30168330516741023596543 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 30168330516741023596543 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock68Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 30168330516741023596543 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 314422407899058274303 1684930904856882839551 30168330516741023596543 (extendProducts ([177917354031751407391,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
