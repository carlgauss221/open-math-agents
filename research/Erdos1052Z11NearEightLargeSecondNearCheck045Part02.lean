import Erdos1052Z11NearEightLargeSecondNearCheck045Part00
import Erdos1052Z11NearEightLargeSecondNearCheck045Part01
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

theorem nearEightLargeSecondNearBlock81Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 1534538522631621049663 (extendProducts ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock81Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock81Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock81Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock81Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock81Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock81Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1371287748987116736511 ([177917354031751407391,648147725985517666303,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 648147725985517666303, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock81Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock81Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock81Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock81Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock81Head1SplitS4
    (nearEightLargeSecondNearBlock81Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock81Head1 :
    ((squareSecondNearHeads81.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads81.drop 1).take 1 = [(177917354031751407391, 648147725985517666303, 1371287748987116736511)])
    nearEightLargeSecondNearBlock81Head1Split

theorem nearEightLargeSecondNearBlock81Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1534538522631621049663 ([177917354031751407391,648147725985517666303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
