import Erdos1052Z11NearEightLargeSecondNearCheck066Part00
import Erdos1052Z11NearEightLargeSecondNearCheck066Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck065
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

theorem nearEightLargeSecondNearBlock116Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 574669824898593973831 ([222800780807521697791,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock116Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock116Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock116Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock116Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock116Head1SplitS4
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock116Head1SplitS5
    (nearEightLargeSecondNearBlock116Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock116Head1 :
    ((squareSecondNearHeads116.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads116.drop 1).take 1 = [(222800780807521697791, 487300670404803166207, 574669824898593973831)])
    nearEightLargeSecondNearBlock116Head1Split

theorem nearEightLargeSecondNearBlock116Tail :
    (squareSecondNearHeads116.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock116 :
    squareSecondNearHeads116.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock116Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock116Head1
    (nearEightLargeSecondNearBlock116Tail))

theorem nearEightLargeSecondNearBlock117Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock117Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 935394667426513682431 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock117Head0SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock117Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock117Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock117Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock117Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock117Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 487300670404803166207 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
