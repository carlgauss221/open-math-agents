import Erdos1052Z11NearEightLargeFirstNearCheck090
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

theorem nearEightLargeFirstNearBlock145Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS6SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS6SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)).drop 11).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 53917788955420250865421) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock145Head0SplitS6SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock145Head0SplitS6SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock145Head0SplitS6SplitT2
    (all_of_parent_slice (i := 11) (k := 2) nearEightLargeFirstNearBlock145Head0SplitS6SplitT3
    (nearEightLargeFirstNearBlock145Head0SplitS6SplitTail))))

theorem nearEightLargeFirstNearBlock145Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1 = [53917788955420250865421])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock145Head0SplitS6Split)

theorem nearEightLargeFirstNearBlock145Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991)).drop 2).take 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear) 114073999773451109268991) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock145Head0SplitS7SplitT0
    (all_of_parent_slice (i := 2) (k := 10) nearEightLargeFirstNearBlock145Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock145Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock145Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).take 1 = [114073999773451109268991])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock145Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock145Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 314422407899058274303, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock145Head0SplitS5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS6
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstNearBlock145Head0SplitS7
    (nearEightLargeFirstNearBlock145Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock145Head0 :
    ((squareFirstNearHeads145.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads145.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 574669824898593973831)])
    nearEightLargeFirstNearBlock145Head0Split

theorem nearEightLargeFirstNearBlock145Tail :
    (squareFirstNearHeads145.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock145 :
    squareFirstNearHeads145.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock145Head0
    (nearEightLargeFirstNearBlock145Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
