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

theorem nearEightLargeSecondNearBlock112Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock112Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock112Head0SplitS7
    (nearEightLargeSecondNearBlock112Head0SplitTail))))))))

theorem nearEightLargeSecondNearBlock112Head0 :
    ((squareSecondNearHeads112.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads112.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 648147725985517666303)])
    nearEightLargeSecondNearBlock112Head0Split

theorem nearEightLargeSecondNearBlock112Tail :
    (squareSecondNearHeads112.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock112 :
    squareSecondNearHeads112.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock112Head0
    (nearEightLargeSecondNearBlock112Tail)

theorem nearEightLargeSecondNearBlock113Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock113Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock113Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock113Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock113Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock113Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [1371287748987116736511])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock113Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock113Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 891203123142730227457 ([222800780807521697791,421232720687428272127,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
