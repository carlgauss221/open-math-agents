import Erdos1052Z11NearEightLargeSecondNearCheck064Part00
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

theorem nearEightLargeSecondNearBlock113Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock113Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock113Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock113Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock113Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock113Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondNearBlock113Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 3) nearEightLargeSecondNearBlock113Head0SplitS6
    (nearEightLargeSecondNearBlock113Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock113Head0 :
    ((squareSecondNearHeads113.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads113.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 891203123142730227457)])
    nearEightLargeSecondNearBlock113Head0Split

theorem nearEightLargeSecondNearBlock113Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 942757631008264484863 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock113Head1SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock113Head1SplitS1SplitT1
    (nearEightLargeSecondNearBlock113Head1SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock113Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock113Head1SplitS1Split)

theorem nearEightLargeSecondNearBlock113Head1SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 921302829984080986111 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
