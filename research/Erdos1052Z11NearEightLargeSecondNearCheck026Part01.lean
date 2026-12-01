import Erdos1052Z11NearEightLargeSecondNearCheck026Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck025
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

theorem nearEightLargeSecondNearBlock46Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 921302829984080986111 ([177917354031751407391,383634630657928331263,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock46Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeSecondNearBlock46Head0SplitS7
    (nearEightLargeSecondNearBlock46Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock46Head0 :
    ((squareSecondNearHeads46.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads46.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 921302829984080986111)])
    nearEightLargeSecondNearBlock46Head0Split

theorem nearEightLargeSecondNearBlock46Tail :
    (squareSecondNearHeads46.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock46 :
    squareSecondNearHeads46.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock46Head0
    (nearEightLargeSecondNearBlock46Tail)

theorem nearEightLargeSecondNearBlock47Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock47Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 1).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock47Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock47Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock47Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock47Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 8439961874473915773151 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock47Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock47Head0SplitS0SplitT1
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondNearBlock47Head0SplitS0SplitT2
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondNearBlock47Head0SplitS0SplitT3
    (nearEightLargeSecondNearBlock47Head0SplitS0SplitTail))))

theorem nearEightLargeSecondNearBlock47Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock47Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock47Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 935394667426513682431 9803234355530954362111 (extendProducts ([177917354031751407391,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
