import Erdos1052Z11NearEightLargeSecondNearCheck091Part00
import Erdos1052Z11NearEightLargeSecondNearCheck091Part01
import Erdos1052Z11NearEightLargeSecondNearCheck091Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck090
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

theorem nearEightLargeSecondNearBlock154Head9SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 648147725985517666303 891203123142730227457 ([421232720687428272127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 648147725985517666303 891203123142730227457 ([421232720687428272127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head9SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 648147725985517666303 891203123142730227457 ([421232720687428272127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 648147725985517666303 891203123142730227457 ([421232720687428272127,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head9Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 648147725985517666303, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock154Head9SplitS0
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeSecondNearBlock154Head9SplitS1
    (nearEightLargeSecondNearBlock154Head9SplitTail))

theorem nearEightLargeSecondNearBlock154Head9 :
    ((squareSecondNearHeads154.drop 23).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads154.drop 23).take 1 = [(421232720687428272127, 648147725985517666303, 891203123142730227457)])
    nearEightLargeSecondNearBlock154Head9Split

theorem nearEightLargeSecondNearBlock154Tail :
    (squareSecondNearHeads154.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154 :
    squareSecondNearHeads154.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock154Head0
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock154Head1
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock154Head2
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock154Head3
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock154Head4
    (all_of_parent_slice (i := 11) (k := 3) nearEightLargeSecondNearBlock154Head5
    (all_of_parent_slice (i := 14) (k := 1) nearEightLargeSecondNearBlock154Head6
    (all_of_parent_slice (i := 15) (k := 1) nearEightLargeSecondNearBlock154Head7
    (all_of_parent_slice (i := 16) (k := 7) nearEightLargeSecondNearBlock154Head8
    (all_of_parent_slice (i := 23) (k := 1) nearEightLargeSecondNearBlock154Head9
    (nearEightLargeSecondNearBlock154Tail))))))))))

theorem nearEightLargeSecondNearBlock155Head0 :
    ((squareSecondNearHeads155.drop 0).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head1 :
    ((squareSecondNearHeads155.drop 2).take 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head2 :
    ((squareSecondNearHeads155.drop 13).take 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 574669824898593973831 ([487300670404803166207,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (487300670404803166207, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock155Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock155Head3SplitS1
    (nearEightLargeSecondNearBlock155Head3SplitTail))

theorem nearEightLargeSecondNearBlock155Head3 :
    ((squareSecondNearHeads155.drop 21).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads155.drop 21).take 1 = [(487300670404803166207, 527497616439822516223, 574669824898593973831)])
    nearEightLargeSecondNearBlock155Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
