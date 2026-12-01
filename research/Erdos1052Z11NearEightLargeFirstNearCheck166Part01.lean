import Erdos1052Z11NearEightLargeFirstNearCheck166Part00
import Erdos1052Z11NearEightLargeFirstNearCheck165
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

theorem nearEightLargeFirstNearBlock260Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 574669824898593973831 ([421232720687428272127,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (421232720687428272127, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock260Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock260Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock260Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock260Head0SplitS3
    (nearEightLargeFirstNearBlock260Head0SplitTail))))

theorem nearEightLargeFirstNearBlock260Head0 :
    ((squareFirstNearHeads260.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads260.drop 0).take 1 = [(421232720687428272127, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstNearBlock260Head0Split

theorem nearEightLargeFirstNearBlock260Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 9) nearEightLargeFirstNearBlock260Head1SplitS0SplitT0
    (nearEightLargeFirstNearBlock260Head1SplitS0SplitTail)

theorem nearEightLargeFirstNearBlock260Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock260Head1SplitS0Split)

theorem nearEightLargeFirstNearBlock260Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock260Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 421232720687428272127 498650091216252698623 648147725985517666303 ([421232720687428272127,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
