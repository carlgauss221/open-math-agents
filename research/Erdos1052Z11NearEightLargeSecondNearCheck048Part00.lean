import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck047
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

theorem nearEightLargeSecondNearBlock84Head4 :
    ((squareSecondNearHeads84.drop 4).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head5SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1197513616878056488663 ([177917354031751407391,942757631008264484863,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1197513616878056488663 ([177917354031751407391,942757631008264484863,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head5SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1197513616878056488663 ([177917354031751407391,942757631008264484863,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1197513616878056488663 ([177917354031751407391,942757631008264484863,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head5SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1197513616878056488663 ([177917354031751407391,942757631008264484863,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1197513616878056488663 ([177917354031751407391,942757631008264484863,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 942757631008264484863, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock84Head5SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock84Head5SplitS1
    (nearEightLargeSecondNearBlock84Head5SplitTail))

theorem nearEightLargeSecondNearBlock84Head5 :
    ((squareSecondNearHeads84.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads84.drop 10).take 1 = [(177917354031751407391, 942757631008264484863, 1197513616878056488663)])
    nearEightLargeSecondNearBlock84Head5Split

theorem nearEightLargeSecondNearBlock84Head6SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head6SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head6SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 942757631008264484863 1371287748987116736511 ([177917354031751407391,942757631008264484863,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 942757631008264484863, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock84Head6SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock84Head6SplitS1
    (nearEightLargeSecondNearBlock84Head6SplitTail))

theorem nearEightLargeSecondNearBlock84Head6 :
    ((squareSecondNearHeads84.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads84.drop 11).take 1 = [(177917354031751407391, 942757631008264484863, 1371287748987116736511)])
    nearEightLargeSecondNearBlock84Head6Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
