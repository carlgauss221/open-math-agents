import Erdos1052Z11NearEightLargeSecondNearCheck042Part00
import Erdos1052Z11NearEightLargeSecondNearCheck042Part01
import Erdos1052Z11NearEightLargeSecondNearCheck042Part02
import Erdos1052Z11NearEightLargeSecondNearCheck042Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck041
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

theorem nearEightLargeSecondNearBlock77Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 1).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock77Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock77Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock77Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock77Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeSecondNearBlock77Head0SplitS0SplitT1
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeSecondNearBlock77Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock77Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock77Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock77Head0SplitS0Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
