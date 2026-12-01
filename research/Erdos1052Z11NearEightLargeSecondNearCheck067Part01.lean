import Erdos1052Z11NearEightLargeSecondNearCheck067Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck066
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

theorem nearEightLargeSecondNearBlock117Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock117Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondNearBlock117Head0SplitS8
    (nearEightLargeSecondNearBlock117Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock117Head0 :
    ((squareSecondNearHeads117.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads117.drop 0).take 1 = [(222800780807521697791, 487300670404803166207, 648147725985517666303)])
    nearEightLargeSecondNearBlock117Head0Split

theorem nearEightLargeSecondNearBlock117Tail :
    (squareSecondNearHeads117.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117 :
    squareSecondNearHeads117.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock117Head0
    (nearEightLargeSecondNearBlock117Tail)

theorem nearEightLargeSecondNearBlock118Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock118Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock118Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock118Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock118Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock118Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock118Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock118Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock118Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock118Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock118Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock118Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 891203123142730227457 ([222800780807521697791,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock118Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
