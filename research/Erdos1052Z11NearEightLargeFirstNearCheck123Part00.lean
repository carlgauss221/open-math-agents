import Erdos1052Z11NearEightLargeFirstNearCheck122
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

theorem nearEightLargeFirstNearBlock191Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock191Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock191Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 574669824898593973831 ([222800780807521697791,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock191Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (222800780807521697791, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock191Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock191Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock191Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock191Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock191Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock191Head0SplitS5
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeFirstNearBlock191Head0SplitS6
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock191Head0SplitS7
    (nearEightLargeFirstNearBlock191Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock191Head0 :
    ((squareFirstNearHeads191.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads191.drop 0).take 1 = [(222800780807521697791, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstNearBlock191Head0Split

theorem nearEightLargeFirstNearBlock191Tail :
    (squareFirstNearHeads191.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock191 :
    squareFirstNearHeads191.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock191Head0
    (nearEightLargeFirstNearBlock191Tail)

theorem nearEightLargeFirstNearBlock192Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock192Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock192Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeFirstNearBlock192Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock192Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock192Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 222800780807521697791 498650091216252698623 648147725985517666303 ([222800780807521697791,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock192Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
