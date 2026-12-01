import Erdos1052Z11NearEightLargeSecondNearCheck047Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck046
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

theorem nearEightLargeSecondNearBlock83Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1371287748987116736511 ([177917354031751407391,921302829984080986111,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 921302829984080986111, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock83Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock83Head2SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock83Head2SplitS2
    (nearEightLargeSecondNearBlock83Head2SplitTail)))

theorem nearEightLargeSecondNearBlock83Head2 :
    ((squareSecondNearHeads83.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads83.drop 2).take 1 = [(177917354031751407391, 921302829984080986111, 1371287748987116736511)])
    nearEightLargeSecondNearBlock83Head2Split

theorem nearEightLargeSecondNearBlock83Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1534538522631621049663 ([177917354031751407391,921302829984080986111,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1534538522631621049663 ([177917354031751407391,921302829984080986111,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1534538522631621049663 ([177917354031751407391,921302829984080986111,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1534538522631621049663 ([177917354031751407391,921302829984080986111,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1534538522631621049663 ([177917354031751407391,921302829984080986111,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 921302829984080986111 1534538522631621049663 ([177917354031751407391,921302829984080986111,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 921302829984080986111, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock83Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock83Head3SplitS1
    (nearEightLargeSecondNearBlock83Head3SplitTail))

theorem nearEightLargeSecondNearBlock83Head3 :
    ((squareSecondNearHeads83.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads83.drop 3).take 1 = [(177917354031751407391, 921302829984080986111, 1534538522631621049663)])
    nearEightLargeSecondNearBlock83Head3Split

theorem nearEightLargeSecondNearBlock83Head4 :
    ((squareSecondNearHeads83.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
