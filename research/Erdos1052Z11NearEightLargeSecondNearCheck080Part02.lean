import Erdos1052Z11NearEightLargeSecondNearCheck080Part00
import Erdos1052Z11NearEightLargeSecondNearCheck080Part01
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

theorem nearEightLargeSecondNearBlock138Head0 :
    ((squareSecondNearHeads138.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head1 :
    ((squareSecondNearHeads138.drop 1).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 574669824898593973831 ([314422407899058274303,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock138Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock138Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondNearBlock138Head2SplitS1
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock138Head2SplitS2
    (nearEightLargeSecondNearBlock138Head2SplitTail)))

theorem nearEightLargeSecondNearBlock138Head2 :
    ((squareSecondNearHeads138.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads138.drop 6).take 1 = [(314422407899058274303, 527497616439822516223, 574669824898593973831)])
    nearEightLargeSecondNearBlock138Head2Split

theorem nearEightLargeSecondNearBlock138Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 527497616439822516223 648147725985517666303 ([314422407899058274303,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
