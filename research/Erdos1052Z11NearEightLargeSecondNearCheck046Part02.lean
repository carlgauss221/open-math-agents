import Erdos1052Z11NearEightLargeSecondNearCheck046Part00
import Erdos1052Z11NearEightLargeSecondNearCheck046Part01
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

theorem nearEightLargeSecondNearBlock82Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 942757631008264484863 ([177917354031751407391,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 942757631008264484863 ([177917354031751407391,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 942757631008264484863 ([177917354031751407391,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 942757631008264484863 ([177917354031751407391,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 891203123142730227457, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock82Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock82Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondNearBlock82Head2SplitS2
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock82Head2SplitS3
    (nearEightLargeSecondNearBlock82Head2SplitTail))))

theorem nearEightLargeSecondNearBlock82Head2 :
    ((squareSecondNearHeads82.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads82.drop 2).take 1 = [(177917354031751407391, 891203123142730227457, 942757631008264484863)])
    nearEightLargeSecondNearBlock82Head2Split

theorem nearEightLargeSecondNearBlock82Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1197513616878056488663 ([177917354031751407391,891203123142730227457,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1197513616878056488663 ([177917354031751407391,891203123142730227457,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1197513616878056488663 ([177917354031751407391,891203123142730227457,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1197513616878056488663 ([177917354031751407391,891203123142730227457,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1197513616878056488663 ([177917354031751407391,891203123142730227457,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1197513616878056488663 ([177917354031751407391,891203123142730227457,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 891203123142730227457, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock82Head3SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock82Head3SplitS1
    (nearEightLargeSecondNearBlock82Head3SplitTail))

theorem nearEightLargeSecondNearBlock82Head3 :
    ((squareSecondNearHeads82.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads82.drop 3).take 1 = [(177917354031751407391, 891203123142730227457, 1197513616878056488663)])
    nearEightLargeSecondNearBlock82Head3Split

theorem nearEightLargeSecondNearBlock82Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1371287748987116736511 ([177917354031751407391,891203123142730227457,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1371287748987116736511 ([177917354031751407391,891203123142730227457,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1371287748987116736511 ([177917354031751407391,891203123142730227457,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1371287748987116736511 ([177917354031751407391,891203123142730227457,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head4SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1371287748987116736511 ([177917354031751407391,891203123142730227457,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 891203123142730227457 1371287748987116736511 ([177917354031751407391,891203123142730227457,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 891203123142730227457, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock82Head4SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock82Head4SplitS1
    (nearEightLargeSecondNearBlock82Head4SplitTail))

theorem nearEightLargeSecondNearBlock82Head4 :
    ((squareSecondNearHeads82.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads82.drop 4).take 1 = [(177917354031751407391, 891203123142730227457, 1371287748987116736511)])
    nearEightLargeSecondNearBlock82Head4Split

theorem nearEightLargeSecondNearBlock82Head5 :
    ((squareSecondNearHeads82.drop 5).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Head6 :
    ((squareSecondNearHeads82.drop 7).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82Tail :
    (squareSecondNearHeads82.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock82 :
    squareSecondNearHeads82.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock82Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock82Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock82Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock82Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock82Head4
    (all_of_parent_slice (i := 5) (k := 2) nearEightLargeSecondNearBlock82Head5
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock82Head6
    (nearEightLargeSecondNearBlock82Tail)))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
