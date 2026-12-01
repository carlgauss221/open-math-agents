import Erdos1052Z11NearEightLargeSecondNearCheck031Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck030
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

theorem nearEightLargeSecondNearBlock54Head3SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 921302829984080986111 ([177917354031751407391,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock54Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock54Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock54Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock54Head3SplitS3
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock54Head3SplitS4
    (nearEightLargeSecondNearBlock54Head3SplitTail)))))

theorem nearEightLargeSecondNearBlock54Head3 :
    ((squareSecondNearHeads54.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads54.drop 7).take 1 = [(177917354031751407391, 421232720687428272127, 921302829984080986111)])
    nearEightLargeSecondNearBlock54Head3Split

theorem nearEightLargeSecondNearBlock54Tail :
    (squareSecondNearHeads54.drop 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock54 :
    squareSecondNearHeads54.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock54Head0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeSecondNearBlock54Head1
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock54Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock54Head3
    (nearEightLargeSecondNearBlock54Tail))))

theorem nearEightLargeSecondNearBlock55Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 6).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 3011361496229313396223 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondNearBlock55Head0SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock55Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock55Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock55Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock55Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock55Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock55Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 4633559988187553595391 (extendProducts ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 4633559988187553595391) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock55Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock55Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock55Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock55Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 935394667426513682431 ([177917354031751407391,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [4633559988187553595391])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock55Head0SplitS2Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
