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

theorem nearEightLargeSecondNearBlock137Head5SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head5SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head5SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head5SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head5SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 527497616439822516223 ([314422407899058274303,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head5Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 487300670404803166207, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock137Head5SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock137Head5SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock137Head5SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock137Head5SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock137Head5SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock137Head5SplitS5
    (nearEightLargeSecondNearBlock137Head5SplitTail))))))

theorem nearEightLargeSecondNearBlock137Head5 :
    ((squareSecondNearHeads137.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads137.drop 9).take 1 = [(314422407899058274303, 487300670404803166207, 527497616439822516223)])
    nearEightLargeSecondNearBlock137Head5Split

theorem nearEightLargeSecondNearBlock137Head6SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head6SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head6SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head6SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 487300670404803166207 574669824898593973831 ([314422407899058274303,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock137Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock137Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock137Head6SplitS1
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock137Head6SplitS2
    (nearEightLargeSecondNearBlock137Head6SplitTail)))

theorem nearEightLargeSecondNearBlock137Head6 :
    ((squareSecondNearHeads137.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads137.drop 10).take 1 = [(314422407899058274303, 487300670404803166207, 574669824898593973831)])
    nearEightLargeSecondNearBlock137Head6Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
