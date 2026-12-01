import Erdos1052Z11NearEightLargeFirstNearCheck004Part00
import Erdos1052Z11NearEightLargeFirstNearCheck004Part01
import Erdos1052Z11NearEightLargeFirstNearCheck004Part02
import Erdos1052Z11NearEightLargeFirstNearCheck004Part03
import Erdos1052Z11NearEightLargeFirstNearCheck002
import Erdos1052Z11NearEightLargeFirstNearCheck003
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

theorem nearEightLargeFirstNearBlock5Head0SplitS2SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock5Head0SplitS2SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock5Head0SplitS2SplitT4 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 7).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock5Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 15).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock5Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 96363567882850084585471 (extendProducts ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock5Head0SplitS2SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock5Head0SplitS2SplitT1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock5Head0SplitS2SplitT2
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeFirstNearBlock5Head0SplitS2SplitT3
    (all_of_parent_slice (i := 7) (k := 8) nearEightLargeFirstNearBlock5Head0SplitS2SplitT4
    (nearEightLargeFirstNearBlock5Head0SplitS2SplitTail)))))

theorem nearEightLargeFirstNearBlock5Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 111400390403704158943 3011361496229313396223 9803234355530954362111 ([111400390403704158943,3011361496229313396223,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [96363567882850084585471])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock5Head0SplitS2Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
