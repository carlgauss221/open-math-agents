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

theorem nearEightLargeSecondNearBlock80Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock80Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeSecondNearBlock80Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock80Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock80Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock80Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock80Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock80Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock80Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock80Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock80Head0SplitS5SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock80Head0SplitS5SplitT1
    (nearEightLargeSecondNearBlock80Head0SplitS5SplitTail))

theorem nearEightLargeSecondNearBlock80Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock80Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock80Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock80Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 942757631008264484863 ([177917354031751407391,648147725985517666303,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock80Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 648147725985517666303, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock80Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock80Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock80Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock80Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock80Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock80Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock80Head0SplitS6
    (nearEightLargeSecondNearBlock80Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock80Head0 :
    ((squareSecondNearHeads80.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads80.drop 0).take 1 = [(177917354031751407391, 648147725985517666303, 942757631008264484863)])
    nearEightLargeSecondNearBlock80Head0Split

theorem nearEightLargeSecondNearBlock80Tail :
    (squareSecondNearHeads80.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock80 :
    squareSecondNearHeads80.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock80Head0
    (nearEightLargeSecondNearBlock80Tail)

theorem nearEightLargeSecondNearBlock81Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock81Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 1371287748987116736511 (extendProducts ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock81Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock81Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock81Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock81Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 1197513616878056488663 ([177917354031751407391,648147725985517666303,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock81Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
