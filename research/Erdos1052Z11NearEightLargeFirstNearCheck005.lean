import Erdos1052Z11NearEightLargeFirstNearCheck005Part00
import Erdos1052Z11NearEightLargeFirstNearCheck005Part01
import Erdos1052Z11NearEightLargeFirstNearCheck005Part02
import Erdos1052Z11NearEightLargeFirstNearCheck005Part03
import Erdos1052Z11NearEightLargeFirstNearCheck004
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

theorem nearEightLargeFirstNearBlock6Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10884592478940280645777 ([111400390403704158943,3011361496229313396223,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10884592478940280645777 ([111400390403704158943,3011361496229313396223,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock6Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10884592478940280645777 ([111400390403704158943,3011361496229313396223,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10884592478940280645777 ([111400390403704158943,3011361496229313396223,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock6Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10884592478940280645777 ([111400390403704158943,3011361496229313396223,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 10884592478940280645777 ([111400390403704158943,3011361496229313396223,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock6Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (111400390403704158943, 3011361496229313396223, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock6Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock6Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock6Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock6Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock6Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock6Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock6Head0SplitS6
    (all_of_parent_slice (i := 10) (k := 3) nearEightLargeFirstNearBlock6Head0SplitS7
    (nearEightLargeFirstNearBlock6Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock6Head0 :
    ((squareFirstNearHeads6.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads6.drop 0).take 1 = [(111400390403704158943, 3011361496229313396223, 10884592478940280645777)])
    nearEightLargeFirstNearBlock6Head0Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
