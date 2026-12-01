import Erdos1052Z11NearEightLargeFirstNearCheck050
import Erdos1052Z11NearEightLargeFirstNearCheck051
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

theorem nearEightLargeFirstNearBlock83Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 2).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 19606468684492554823507 (extendProducts ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear) 19606468684492554823507) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock83Head0SplitS7SplitT0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstNearBlock83Head0SplitS7SplitT1
    (nearEightLargeFirstNearBlock83Head0SplitS7SplitTail))

theorem nearEightLargeFirstNearBlock83Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 1 = [19606468684492554823507])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock83Head0SplitS7Split)

theorem nearEightLargeFirstNearBlock83Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 383634630657928331263, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock83Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeFirstNearBlock83Head0SplitS8
    (nearEightLargeFirstNearBlock83Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock83Head0 :
    ((squareFirstNearHeads83.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads83.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 921302829984080986111)])
    nearEightLargeFirstNearBlock83Head0Split

theorem nearEightLargeFirstNearBlock83Tail :
    (squareFirstNearHeads83.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock83 :
    squareFirstNearHeads83.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock83Head0
    (nearEightLargeFirstNearBlock83Tail)

theorem nearEightLargeFirstNearBlock84Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock84Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 4).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
