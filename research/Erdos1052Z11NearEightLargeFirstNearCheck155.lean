import Erdos1052Z11NearEightLargeFirstNearCheck155Part00
import Erdos1052Z11NearEightLargeFirstNearCheck155Part01
import Erdos1052Z11NearEightLargeFirstNearCheck155Part02
import Erdos1052Z11NearEightLargeFirstNearCheck155Part03
import Erdos1052Z11NearEightLargeFirstNearCheck154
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

theorem nearEightLargeFirstNearBlock243Head6SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 921302829984080986111 ([342821937246779184127,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 921302829984080986111 ([342821937246779184127,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head6SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 921302829984080986111 ([342821937246779184127,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 921302829984080986111 ([342821937246779184127,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head6SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 921302829984080986111 ([342821937246779184127,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 921302829984080986111 ([342821937246779184127,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 574669824898593973831, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock243Head6SplitS0
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock243Head6SplitS1
    (nearEightLargeFirstNearBlock243Head6SplitTail))

theorem nearEightLargeFirstNearBlock243Head6 :
    ((squareFirstNearHeads243.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads243.drop 12).take 1 = [(342821937246779184127, 574669824898593973831, 921302829984080986111)])
    nearEightLargeFirstNearBlock243Head6Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
