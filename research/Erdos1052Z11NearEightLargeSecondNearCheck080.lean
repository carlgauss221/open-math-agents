import Erdos1052Z11NearEightLargeSecondNearCheck080Part00
import Erdos1052Z11NearEightLargeSecondNearCheck080Part01
import Erdos1052Z11NearEightLargeSecondNearCheck080Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck079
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

theorem nearEightLargeSecondNearBlock138Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head3SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock138Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock138Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock138Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeSecondNearBlock138Head3SplitS3
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeSecondNearBlock138Head3SplitS4
    (nearEightLargeSecondNearBlock138Head3SplitTail)))))

theorem nearEightLargeSecondNearBlock138Head3 :
    ((squareSecondNearHeads138.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads138.drop 7).take 1 = [(314422407899058274303, 527497616439822516223, 648147725985517666303)])
    nearEightLargeSecondNearBlock138Head3Split

theorem nearEightLargeSecondNearBlock138Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 ([314422407899058274303,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 ([314422407899058274303,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 ([314422407899058274303,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 ([314422407899058274303,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head4SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 ([314422407899058274303,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 891203123142730227457 ([314422407899058274303,527497616439822516223,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 527497616439822516223, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock138Head4SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock138Head4SplitS1
    (nearEightLargeSecondNearBlock138Head4SplitTail))

theorem nearEightLargeSecondNearBlock138Head4 :
    ((squareSecondNearHeads138.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads138.drop 8).take 1 = [(314422407899058274303, 527497616439822516223, 891203123142730227457)])
    nearEightLargeSecondNearBlock138Head4Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
