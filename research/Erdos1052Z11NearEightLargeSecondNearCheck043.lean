import Erdos1052Z11NearEightLargeSecondNearCheck043Part00
import Erdos1052Z11NearEightLargeSecondNearCheck043Part01
import Erdos1052Z11NearEightLargeSecondNearCheck043Part02
import Erdos1052Z11NearEightLargeSecondNearCheck043Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck042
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

theorem nearEightLargeSecondNearBlock78Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1684930904856882839551 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock78Head0SplitS5SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock78Head0SplitS5SplitT1
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeSecondNearBlock78Head0SplitS5SplitT2
    (nearEightLargeSecondNearBlock78Head0SplitS5SplitTail)))

theorem nearEightLargeSecondNearBlock78Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock78Head0SplitS5Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
