import Erdos1052Z11NearEightLargeSecondNearCheck060Part00
import Erdos1052Z11NearEightLargeSecondNearCheck060Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck059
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

theorem nearEightLargeSecondNearBlock106Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock106Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 935394667426513682431 ([222800780807521697791,383634630657928331263,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock106Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 383634630657928331263, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock106Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock106Head0SplitS7
    (nearEightLargeSecondNearBlock106Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock106Head0 :
    ((squareSecondNearHeads106.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads106.drop 0).take 1 = [(222800780807521697791, 383634630657928331263, 935394667426513682431)])
    nearEightLargeSecondNearBlock106Head0Split

theorem nearEightLargeSecondNearBlock106Tail :
    (squareSecondNearHeads106.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock106 :
    squareSecondNearHeads106.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock106Head0
    (nearEightLargeSecondNearBlock106Tail)

theorem nearEightLargeSecondNearBlock107Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1197513616878056488663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1197513616878056488663) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock107Head0SplitS0SplitT0
    (nearEightLargeSecondNearBlock107Head0SplitS0SplitTail)

theorem nearEightLargeSecondNearBlock107Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1197513616878056488663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock107Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock107Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock107Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1371287748987116736511 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock107Head0SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondNearBlock107Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock107Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock107Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock107Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock107Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,383634630657928331263,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
