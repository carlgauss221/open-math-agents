import Erdos1052Z11NearEightLargeFirstNearCheck001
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

theorem nearEightLargeFirstNearBlock3Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 30168330516741023596543 ([111400390403704158943,2721148123422585257983,30168330516741023596543].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 2721148123422585257983, 30168330516741023596543) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock3Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock3Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock3Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock3Head0SplitS3
    (nearEightLargeFirstNearBlock3Head0SplitTail))))

theorem nearEightLargeFirstNearBlock3Head0 :
    ((squareFirstNearHeads3.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads3.drop 0).take 1 = [(111400390403704158943, 2721148123422585257983, 30168330516741023596543)])
    nearEightLargeFirstNearBlock3Head0Split

theorem nearEightLargeFirstNearBlock3Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock3Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 2721148123422585257983 39212932150208625594367 ([111400390403704158943,2721148123422585257983,39212932150208625594367].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
