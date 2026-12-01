import Erdos1052Z11NearEightLargeFirstNearCheck073Part00
import Erdos1052Z11NearEightLargeFirstNearCheck072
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

theorem nearEightLargeFirstNearBlock117Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1545350439897193424527 ([177917354031751407391,498650091216252698623,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1545350439897193424527 ([177917354031751407391,498650091216252698623,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head1SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1545350439897193424527 ([177917354031751407391,498650091216252698623,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1545350439897193424527 ([177917354031751407391,498650091216252698623,1545350439897193424527].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 498650091216252698623, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock117Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock117Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock117Head1SplitS2
    (nearEightLargeFirstNearBlock117Head1SplitTail)))

theorem nearEightLargeFirstNearBlock117Head1 :
    ((squareFirstNearHeads117.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads117.drop 1).take 1 = [(177917354031751407391, 498650091216252698623, 1545350439897193424527)])
    nearEightLargeFirstNearBlock117Head1Split

theorem nearEightLargeFirstNearBlock117Head2SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head2SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head2SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head2SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock117Head2SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeFirstNearBlock117Head2SplitS0SplitT1
    (nearEightLargeFirstNearBlock117Head2SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock117Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock117Head2SplitS0Split)

theorem nearEightLargeFirstNearBlock117Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head2SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1684930904856882839551 ([177917354031751407391,498650091216252698623,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock117Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 498650091216252698623, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock117Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock117Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeFirstNearBlock117Head2SplitS2
    (nearEightLargeFirstNearBlock117Head2SplitTail)))

theorem nearEightLargeFirstNearBlock117Head2 :
    ((squareFirstNearHeads117.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads117.drop 2).take 1 = [(177917354031751407391, 498650091216252698623, 1684930904856882839551)])
    nearEightLargeFirstNearBlock117Head2Split

theorem nearEightLargeFirstNearBlock117Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1729323243444820508671 ([177917354031751407391,498650091216252698623,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 1729323243444820508671 ([177917354031751407391,498650091216252698623,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
