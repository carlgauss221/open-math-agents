import Erdos1052Z11NearEightLargeFirstNearCheck162Part00
import Erdos1052Z11NearEightLargeFirstNearCheck162Part01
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

theorem nearEightLargeFirstNearBlock254Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 648147725985517666303 ([383634630657928331263,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 498650091216252698623, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock254Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock254Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock254Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock254Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeFirstNearBlock254Head0SplitS4
    (nearEightLargeFirstNearBlock254Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock254Head0 :
    ((squareFirstNearHeads254.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads254.drop 0).take 1 = [(383634630657928331263, 498650091216252698623, 648147725985517666303)])
    nearEightLargeFirstNearBlock254Head0Split

theorem nearEightLargeFirstNearBlock254Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 921302829984080986111 ([383634630657928331263,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 921302829984080986111 ([383634630657928331263,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 921302829984080986111 ([383634630657928331263,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 921302829984080986111 ([383634630657928331263,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 921302829984080986111 ([383634630657928331263,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 383634630657928331263 498650091216252698623 921302829984080986111 ([383634630657928331263,498650091216252698623,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock254Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (383634630657928331263, 498650091216252698623, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock254Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeFirstNearBlock254Head1SplitS1
    (nearEightLargeFirstNearBlock254Head1SplitTail))

theorem nearEightLargeFirstNearBlock254Head1 :
    ((squareFirstNearHeads254.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads254.drop 1).take 1 = [(383634630657928331263, 498650091216252698623, 921302829984080986111)])
    nearEightLargeFirstNearBlock254Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
