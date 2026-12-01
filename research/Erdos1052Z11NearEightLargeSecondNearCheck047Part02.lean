import Erdos1052Z11NearEightLargeSecondNearCheck047Part00
import Erdos1052Z11NearEightLargeSecondNearCheck047Part01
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

theorem nearEightLargeSecondNearBlock83Head5 :
    ((squareSecondNearHeads83.drop 5).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83Tail :
    (squareSecondNearHeads83.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock83 :
    squareSecondNearHeads83.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock83Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock83Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock83Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock83Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock83Head4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock83Head5
    (nearEightLargeSecondNearBlock83Tail))))))

theorem nearEightLargeSecondNearBlock84Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock84Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 1371287748987116736511 (extendProducts ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock84Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock84Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock84Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock84Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock84Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock84Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 935394667426513682431 942757631008264484863 ([177917354031751407391,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
