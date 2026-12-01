import Erdos1052Z11NearEightLargeFirstNearCheck001Part00
import Erdos1052Z11NearEightLargeFirstNearCheck000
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

theorem nearEightLargeFirstNearBlock1Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock1Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock1Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 52312028114205820387327 (extendProducts ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear) 52312028114205820387327) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock1Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock1Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock1Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock1Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [52312028114205820387327])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock1Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock1Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock1Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock1Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 19606468684492554823507 ([111400390403704158943,2721148123422585257983,19606468684492554823507].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock1Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 2721148123422585257983, 19606468684492554823507) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock1Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock1Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock1Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock1Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock1Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock1Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeFirstNearBlock1Head0SplitS6
    (nearEightLargeFirstNearBlock1Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock1Head0 :
    ((squareFirstNearHeads1.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads1.drop 0).take 1 = [(111400390403704158943, 2721148123422585257983, 19606468684492554823507)])
    nearEightLargeFirstNearBlock1Head0Split

theorem nearEightLargeFirstNearBlock1Tail :
    (squareFirstNearHeads1.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock1 :
    squareFirstNearHeads1.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock1Head0
    (nearEightLargeFirstNearBlock1Tail)

theorem nearEightLargeFirstNearBlock2Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 30168330516741023596543 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock2Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock2Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock2Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock2Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock2Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
