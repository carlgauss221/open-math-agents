import Erdos1052Z11NearEightLargeSecondNearCheck081Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck080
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

theorem nearEightLargeSecondNearBlock138Head9 :
    ((squareSecondNearHeads138.drop 18).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Tail :
    (squareSecondNearHeads138.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138 :
    squareSecondNearHeads138.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock138Head0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeSecondNearBlock138Head1
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock138Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock138Head3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock138Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock138Head5
    (all_of_parent_slice (i := 10) (k := 6) nearEightLargeSecondNearBlock138Head6
    (all_of_parent_slice (i := 16) (k := 1) nearEightLargeSecondNearBlock138Head7
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeSecondNearBlock138Head8
    (all_of_parent_slice (i := 18) (k := 6) nearEightLargeSecondNearBlock138Head9
    (nearEightLargeSecondNearBlock138Tail))))))))))

theorem nearEightLargeSecondNearBlock139Head0 :
    ((squareSecondNearHeads139.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock139Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 648147725985517666303 891203123142730227457 ([314422407899058274303,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 648147725985517666303 891203123142730227457 ([314422407899058274303,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock139Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 648147725985517666303 891203123142730227457 ([314422407899058274303,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 648147725985517666303 891203123142730227457 ([314422407899058274303,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock139Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 648147725985517666303 891203123142730227457 ([314422407899058274303,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 648147725985517666303 891203123142730227457 ([314422407899058274303,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock139Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 648147725985517666303, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock139Head1SplitS0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock139Head1SplitS1
    (nearEightLargeSecondNearBlock139Head1SplitTail))

theorem nearEightLargeSecondNearBlock139Head1 :
    ((squareSecondNearHeads139.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads139.drop 1).take 1 = [(314422407899058274303, 648147725985517666303, 891203123142730227457)])
    nearEightLargeSecondNearBlock139Head1Split

theorem nearEightLargeSecondNearBlock139Head2 :
    ((squareSecondNearHeads139.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
