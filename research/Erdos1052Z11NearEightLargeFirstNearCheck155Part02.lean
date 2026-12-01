import Erdos1052Z11NearEightLargeFirstNearCheck155Part00
import Erdos1052Z11NearEightLargeFirstNearCheck155Part01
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

theorem nearEightLargeFirstNearBlock243Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 935394667426513682431 ([342821937246779184127,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 935394667426513682431 ([342821937246779184127,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 935394667426513682431 ([342821937246779184127,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 935394667426513682431 ([342821937246779184127,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 935394667426513682431 ([342821937246779184127,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 935394667426513682431 ([342821937246779184127,498650091216252698623,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 498650091216252698623, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock243Head2SplitS0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock243Head2SplitS1
    (nearEightLargeFirstNearBlock243Head2SplitTail))

theorem nearEightLargeFirstNearBlock243Head2 :
    ((squareFirstNearHeads243.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads243.drop 2).take 1 = [(342821937246779184127, 498650091216252698623, 935394667426513682431)])
    nearEightLargeFirstNearBlock243Head2Split

theorem nearEightLargeFirstNearBlock243Head3 :
    ((squareFirstNearHeads243.drop 3).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head4SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head4SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 574669824898593973831 648147725985517666303 ([342821937246779184127,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
