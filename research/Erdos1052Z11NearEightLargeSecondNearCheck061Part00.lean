import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck060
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

theorem nearEightLargeSecondNearBlock107Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock107Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock107Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock107Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock107Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock107Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock107Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock107Head0SplitS6
    (nearEightLargeSecondNearBlock107Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock107Head0 :
    ((squareSecondNearHeads107.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads107.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 942757631008264484863)])
    nearEightLargeSecondNearBlock107Head0Split

theorem nearEightLargeSecondNearBlock107Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock107Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock107Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock107Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock107Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock107Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock107Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 1197513616878056488663 ([222800780807521697791,383634630657928331263,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock107Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock107Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock107Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock107Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock107Head1SplitS4
    (nearEightLargeSecondNearBlock107Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock107Head1 :
    ((squareSecondNearHeads107.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads107.drop 1).take 1 = [(222800780807521697791, 383634630657928331263, 1197513616878056488663)])
    nearEightLargeSecondNearBlock107Head1Split

theorem nearEightLargeSecondNearBlock107Tail :
    (squareSecondNearHeads107.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107 :
    squareSecondNearHeads107.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock107Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock107Head1
    (nearEightLargeSecondNearBlock107Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
