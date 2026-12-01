import Erdos1052Z11NearEightLargeSecondNearCheck064Part00
import Erdos1052Z11NearEightLargeSecondNearCheck064Part01
import Erdos1052Z11NearEightLargeSecondNearCheck064Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck063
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

theorem nearEightLargeSecondNearBlock113Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock113Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock113Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock113Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock113Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock113Head1SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock113Head1SplitS5
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock113Head1SplitS6
    (nearEightLargeSecondNearBlock113Head1SplitTail)))))))

theorem nearEightLargeSecondNearBlock113Head1 :
    ((squareSecondNearHeads113.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads113.drop 1).take 1 = [(222800780807521697791, 421232720687428272127, 921302829984080986111)])
    nearEightLargeSecondNearBlock113Head1Split

theorem nearEightLargeSecondNearBlock113Tail :
    (squareSecondNearHeads113.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113 :
    squareSecondNearHeads113.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock113Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock113Head1
    (nearEightLargeSecondNearBlock113Tail))

theorem nearEightLargeSecondNearBlock114Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock114Head0SplitS0SplitT0
    (nearEightLargeSecondNearBlock114Head0SplitS0SplitTail)

theorem nearEightLargeSecondNearBlock114Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock114Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock114Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock114Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock114Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock114Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock114Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 935394667426513682431 ([222800780807521697791,421232720687428272127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock114Head0SplitS2Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
