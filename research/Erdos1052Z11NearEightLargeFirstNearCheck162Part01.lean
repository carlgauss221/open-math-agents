import Erdos1052Z11NearEightLargeFirstNearCheck162Part00
import Erdos1052Z11NearEightLargeFirstNearCheck161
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

theorem nearEightLargeFirstNearBlock253Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 574669824898593973831 ([383634630657928331263,498650091216252698623,574669824898593973831].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 498650091216252698623, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock253Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock253Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeFirstNearBlock253Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock253Head1SplitS3
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeFirstNearBlock253Head1SplitS4
    (nearEightLargeFirstNearBlock253Head1SplitTail)))))

theorem nearEightLargeFirstNearBlock253Head1 :
    ((squareFirstNearHeads253.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads253.drop 1).take 1 = [(383634630657928331263, 498650091216252698623, 574669824898593973831)])
    nearEightLargeFirstNearBlock253Head1Split

theorem nearEightLargeFirstNearBlock253Tail :
    (squareFirstNearHeads253.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock253 :
    squareFirstNearHeads253.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock253Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock253Head1
    (nearEightLargeFirstNearBlock253Tail))

theorem nearEightLargeFirstNearBlock254Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 921302829984080986111 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock254Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock254Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock254Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock254Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock254Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock254Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 935394667426513682431 (extendProducts ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock254Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeFirstNearBlock254Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock254Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock254Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock254Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
