import Erdos1052Z11NearEightLargeFirstNearCheck145Part00
import Erdos1052Z11NearEightLargeFirstNearCheck145Part01
import Erdos1052Z11NearEightLargeFirstNearCheck144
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

theorem nearEightLargeFirstNearBlock228Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 ([314422407899058274303,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 ([314422407899058274303,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock228Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 ([314422407899058274303,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 527497616439822516223 ([314422407899058274303,498650091216252698623,527497616439822516223].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock228Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 498650091216252698623, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock228Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock228Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock228Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock228Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock228Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeFirstNearBlock228Head0SplitS5
    (nearEightLargeFirstNearBlock228Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock228Head0 :
    ((squareFirstNearHeads228.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads228.drop 0).take 1 = [(314422407899058274303, 498650091216252698623, 527497616439822516223)])
    nearEightLargeFirstNearBlock228Head0Split

theorem nearEightLargeFirstNearBlock228Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock228Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock228Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock228Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 498650091216252698623 574669824898593973831 ([314422407899058274303,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock228Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock228Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock228Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock228Head1SplitS2
    (nearEightLargeFirstNearBlock228Head1SplitTail)))

theorem nearEightLargeFirstNearBlock228Head1 :
    ((squareFirstNearHeads228.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads228.drop 1).take 1 = [(314422407899058274303, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstNearBlock228Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
