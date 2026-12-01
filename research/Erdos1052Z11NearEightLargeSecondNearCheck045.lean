import Erdos1052Z11NearEightLargeSecondNearCheck045Part00
import Erdos1052Z11NearEightLargeSecondNearCheck045Part01
import Erdos1052Z11NearEightLargeSecondNearCheck045Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck044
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

theorem nearEightLargeSecondNearBlock81Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 648147725985517666303, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock81Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock81Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock81Head2SplitS2
    (nearEightLargeSecondNearBlock81Head2SplitTail)))

theorem nearEightLargeSecondNearBlock81Head2 :
    ((squareSecondNearHeads81.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads81.drop 2).take 1 = [(177917354031751407391, 648147725985517666303, 1534538522631621049663)])
    nearEightLargeSecondNearBlock81Head2Split

theorem nearEightLargeSecondNearBlock81Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1545350439897193424527 ([177917354031751407391,648147725985517666303,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 648147725985517666303, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock81Head3SplitS0
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock81Head3SplitS1
    (nearEightLargeSecondNearBlock81Head3SplitTail))

theorem nearEightLargeSecondNearBlock81Head3 :
    ((squareSecondNearHeads81.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads81.drop 3).take 1 = [(177917354031751407391, 648147725985517666303, 1545350439897193424527)])
    nearEightLargeSecondNearBlock81Head3Split

theorem nearEightLargeSecondNearBlock81Head4 :
    ((squareSecondNearHeads81.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head5 :
    ((squareSecondNearHeads81.drop 5).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Tail :
    (squareSecondNearHeads81.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81 :
    squareSecondNearHeads81.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock81Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock81Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock81Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock81Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock81Head4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock81Head5
    (nearEightLargeSecondNearBlock81Tail))))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
