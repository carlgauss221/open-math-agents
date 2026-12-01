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

theorem nearEightLargeFirstNearBlock242Head4SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head4SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head4SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head4SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 574669824898593973831 ([342821937246779184127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (342821937246779184127, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock242Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock242Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock242Head4SplitS2
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstNearBlock242Head4SplitS3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock242Head4SplitS4
    (nearEightLargeFirstNearBlock242Head4SplitTail)))))

theorem nearEightLargeFirstNearBlock242Head4 :
    ((squareFirstNearHeads242.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads242.drop 9).take 1 = [(342821937246779184127, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstNearBlock242Head4Split

theorem nearEightLargeFirstNearBlock242Tail :
    (squareFirstNearHeads242.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock242 :
    squareFirstNearHeads242.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock242Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock242Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock242Head2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock242Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstNearBlock242Head4
    (nearEightLargeFirstNearBlock242Tail)))))

theorem nearEightLargeFirstNearBlock243Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock243Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock243Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock243Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock243Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock243Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock243Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock243Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 342821937246779184127 498650091216252698623 648147725985517666303 ([342821937246779184127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
