import Erdos1052Z11NearEightLargeFirstNearCheck141Part00
import Erdos1052Z11NearEightLargeFirstNearCheck141Part01
import Erdos1052Z11NearEightLargeFirstNearCheck141Part02
import Erdos1052Z11NearEightLargeFirstNearCheck140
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

theorem nearEightLargeFirstNearBlock222Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 487300670404803166207 ([314422407899058274303,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (314422407899058274303, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock222Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock222Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock222Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock222Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock222Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock222Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstNearBlock222Head0SplitS6
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeFirstNearBlock222Head0SplitS7
    (nearEightLargeFirstNearBlock222Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock222Head0 :
    ((squareFirstNearHeads222.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads222.drop 0).take 1 = [(314422407899058274303, 421232720687428272127, 487300670404803166207)])
    nearEightLargeFirstNearBlock222Head0Split

theorem nearEightLargeFirstNearBlock222Tail :
    (squareFirstNearHeads222.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock222 :
    squareFirstNearHeads222.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock222Head0
    (nearEightLargeFirstNearBlock222Tail)

theorem nearEightLargeFirstNearBlock223Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 574669824898593973831 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 574669824898593973831) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock223Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock223Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock223Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock223Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [574669824898593973831])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock223Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock223Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 6).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 648147725985517666303 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstNearBlock223Head0SplitS1SplitT0
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstNearBlock223Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock223Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock223Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock223Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock223Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock223Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 314422407899058274303 421232720687428272127 498650091216252698623 921302829984080986111 (extendProducts ([314422407899058274303,421232720687428272127,498650091216252698623].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
