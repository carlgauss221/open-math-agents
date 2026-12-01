import Erdos1052Z11NearEightLargeSecondNearCheck057Part00
import Erdos1052Z11NearEightLargeSecondNearCheck057Part01
import Erdos1052Z11NearEightLargeSecondNearCheck057Part02
import Erdos1052Z11NearEightLargeSecondNearCheck057Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondNearBlock103Head0SplitS2SplitT3 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock103Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 1545350439897193424527 (extendProducts ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock103Head0SplitS2SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock103Head0SplitS2SplitT1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock103Head0SplitS2SplitT2
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondNearBlock103Head0SplitS2SplitT3
    (nearEightLargeSecondNearBlock103Head0SplitS2SplitTail))))

theorem nearEightLargeSecondNearBlock103Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 383634630657928331263 648147725985517666303 ([222800780807521697791,383634630657928331263,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock103Head0SplitS2Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
