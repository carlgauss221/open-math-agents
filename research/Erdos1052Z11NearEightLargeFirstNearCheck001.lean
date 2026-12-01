import Erdos1052Z11NearEightLargeFirstNearCheck001Part00
import Erdos1052Z11NearEightLargeFirstNearCheck001Part01
import Erdos1052Z11NearEightLargeFirstNearCheck001Part02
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

theorem nearEightLargeFirstNearBlock2Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 45546842632128360292351 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 45546842632128360292351 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 45546842632128360292351 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 45546842632128360292351 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 45546842632128360292351 (extendProducts ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock2Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock2Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock2Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock2Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [45546842632128360292351])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock2Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock2Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 27869410607018449829887 ([111400390403704158943,2721148123422585257983,27869410607018449829887].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 2721148123422585257983, 27869410607018449829887) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock2Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock2Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock2Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock2Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstNearBlock2Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstNearBlock2Head0SplitS5
    (nearEightLargeFirstNearBlock2Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock2Head0 :
    ((squareFirstNearHeads2.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads2.drop 0).take 1 = [(111400390403704158943, 2721148123422585257983, 27869410607018449829887)])
    nearEightLargeFirstNearBlock2Head0Split

theorem nearEightLargeFirstNearBlock2Tail :
    (squareFirstNearHeads2.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock2 :
    squareFirstNearHeads2.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock2Head0
    (nearEightLargeFirstNearBlock2Tail)

theorem nearEightLargeFirstNearBlock3Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 2).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 11).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 39212932150208625594367 (extendProducts ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock3Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 9) nearEightLargeFirstNearBlock3Head0SplitS0SplitT1
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock3Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock3Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock3Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock3Head0SplitS0Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
