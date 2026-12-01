import Erdos1052Z11NearEightLargeSecondNearCheck028Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck027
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

theorem nearEightLargeSecondNearBlock49Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 3011361496229313396223 (extendProducts ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock49Head1SplitS2SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondNearBlock49Head1SplitS2SplitT1
    (nearEightLargeSecondNearBlock49Head1SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock49Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock49Head1SplitS2Split)

theorem nearEightLargeSecondNearBlock49Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1371287748987116736511 ([177917354031751407391,383634630657928331263,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 383634630657928331263, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock49Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock49Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock49Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock49Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock49Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock49Head1SplitS5
    (nearEightLargeSecondNearBlock49Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock49Head1 :
    ((squareSecondNearHeads49.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads49.drop 1).take 1 = [(177917354031751407391, 383634630657928331263, 1371287748987116736511)])
    nearEightLargeSecondNearBlock49Head1Split

theorem nearEightLargeSecondNearBlock49Tail :
    (squareSecondNearHeads49.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock49 :
    squareSecondNearHeads49.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock49Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock49Head1
    (nearEightLargeSecondNearBlock49Tail))

theorem nearEightLargeSecondNearBlock50Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 383634630657928331263 1534538522631621049663 1994594657339799240703 (extendProducts ([177917354031751407391,383634630657928331263,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
