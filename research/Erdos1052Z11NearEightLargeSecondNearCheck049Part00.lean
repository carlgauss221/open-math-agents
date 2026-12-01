import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck048
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondNearHeads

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

theorem nearEightLargeSecondNearBlock87Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS5SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)).drop 9).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 53917788955420250865421 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 53917788955420250865421) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock87Head0SplitS5SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock87Head0SplitS5SplitT1
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondNearBlock87Head0SplitS5SplitT2
    (nearEightLargeSecondNearBlock87Head0SplitS5SplitTail)))

theorem nearEightLargeSecondNearBlock87Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).take 1 = [53917788955420250865421])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock87Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock87Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 114073999773451109268991 (extendProducts ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 114073999773451109268991) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock87Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock87Head0SplitS6SplitT1
    (nearEightLargeSecondNearBlock87Head0SplitS6SplitTail))

theorem nearEightLargeSecondNearBlock87Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 1 = [114073999773451109268991])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock87Head0SplitS6Split)

theorem nearEightLargeSecondNearBlock87Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 574669824898593973831 ([222800780807521697791,314422407899058274303,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 314422407899058274303, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock87Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock87Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock87Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock87Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock87Head0SplitS4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock87Head0SplitS5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock87Head0SplitS6
    (nearEightLargeSecondNearBlock87Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock87Head0 :
    ((squareSecondNearHeads87.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads87.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 574669824898593973831)])
    nearEightLargeSecondNearBlock87Head0Split

theorem nearEightLargeSecondNearBlock87Tail :
    (squareSecondNearHeads87.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock87 :
    squareSecondNearHeads87.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock87Head0
    (nearEightLargeSecondNearBlock87Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
