import Erdos1052Z11NearEightLargeFirstNearCheck057Part00
import Erdos1052Z11NearEightLargeFirstNearCheck056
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

theorem nearEightLargeFirstNearBlock90Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock90Head0SplitS5SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock90Head0SplitS5SplitT1
    (nearEightLargeFirstNearBlock90Head0SplitS5SplitTail))

theorem nearEightLargeFirstNearBlock90Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock90Head0SplitS5Split)

theorem nearEightLargeFirstNearBlock90Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1684930904856882839551 ([177917354031751407391,383634630657928331263,1684930904856882839551].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock90Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock90Head0SplitS8
    (nearEightLargeFirstNearBlock90Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock90Head0 :
    ((squareFirstNearHeads90.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads90.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 1684930904856882839551)])
    nearEightLargeFirstNearBlock90Head0Split

theorem nearEightLargeFirstNearBlock90Tail :
    (squareFirstNearHeads90.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock90 :
    squareFirstNearHeads90.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock90Head0
    (nearEightLargeFirstNearBlock90Tail)

theorem nearEightLargeFirstNearBlock91Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,383634630657928331263,1729323243444820508671].foldl extendProducts nearFifthBaseFirstNear) 1994594657339799240703)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
