import Erdos1052Z11NearEightLargeSecondNearCheck030Part00
import Erdos1052Z11NearEightLargeSecondNearCheck030Part01
import Erdos1052Z11NearEightLargeSecondNearCheck030Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondNearBlock54Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)).drop 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 2190080839788595206463 ([177917354031751407391,383634630657928331263,2190080839788595206463].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 2190080839788595206463) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock54Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock54Head0SplitS1
    (nearEightLargeSecondNearBlock54Head0SplitTail))

theorem nearEightLargeSecondNearBlock54Head0 :
    ((squareSecondNearHeads54.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads54.drop 0).take 1 = [(177917354031751407391, 383634630657928331263, 2190080839788595206463)])
    nearEightLargeSecondNearBlock54Head0Split

theorem nearEightLargeSecondNearBlock54Head1 :
    ((squareSecondNearHeads54.drop 1).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 891203123142730227457 ([177917354031751407391,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock54Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock54Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock54Head2SplitS2
    (nearEightLargeSecondNearBlock54Head2SplitTail)))

theorem nearEightLargeSecondNearBlock54Head2 :
    ((squareSecondNearHeads54.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads54.drop 6).take 1 = [(177917354031751407391, 421232720687428272127, 891203123142730227457)])
    nearEightLargeSecondNearBlock54Head2Split

theorem nearEightLargeSecondNearBlock54Head3SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
