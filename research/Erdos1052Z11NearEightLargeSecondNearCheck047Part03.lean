import Erdos1052Z11NearEightLargeSecondNearCheck047Part00
import Erdos1052Z11NearEightLargeSecondNearCheck047Part01
import Erdos1052Z11NearEightLargeSecondNearCheck047Part02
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

theorem nearEightLargeSecondNearBlock84Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 935394667426513682431, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock84Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock84Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock84Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock84Head0SplitS3
    (nearEightLargeSecondNearBlock84Head0SplitTail))))

theorem nearEightLargeSecondNearBlock84Head0 :
    ((squareSecondNearHeads84.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads84.drop 0).take 1 = [(177917354031751407391, 935394667426513682431, 942757631008264484863)])
    nearEightLargeSecondNearBlock84Head0Split

theorem nearEightLargeSecondNearBlock84Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1197513616878056488663 ([177917354031751407391,935394667426513682431,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 935394667426513682431, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock84Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock84Head1SplitS1
    (nearEightLargeSecondNearBlock84Head1SplitTail))

theorem nearEightLargeSecondNearBlock84Head1 :
    ((squareSecondNearHeads84.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads84.drop 1).take 1 = [(177917354031751407391, 935394667426513682431, 1197513616878056488663)])
    nearEightLargeSecondNearBlock84Head1Split

theorem nearEightLargeSecondNearBlock84Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 1371287748987116736511 ([177917354031751407391,935394667426513682431,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 935394667426513682431, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock84Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock84Head2SplitS1
    (nearEightLargeSecondNearBlock84Head2SplitTail))

theorem nearEightLargeSecondNearBlock84Head2 :
    ((squareSecondNearHeads84.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads84.drop 2).take 1 = [(177917354031751407391, 935394667426513682431, 1371287748987116736511)])
    nearEightLargeSecondNearBlock84Head2Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
