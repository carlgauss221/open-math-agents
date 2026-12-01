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

theorem nearEightLargeSecondNearBlock153Tail :
    (squareSecondNearHeads153.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153 :
    squareSecondNearHeads153.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 16) nearEightLargeSecondNearBlock153Head0
    (all_of_parent_slice (i := 16) (k := 1) nearEightLargeSecondNearBlock153Head1
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeSecondNearBlock153Head2
    (all_of_parent_slice (i := 18) (k := 1) nearEightLargeSecondNearBlock153Head3
    (all_of_parent_slice (i := 19) (k := 1) nearEightLargeSecondNearBlock153Head4
    (all_of_parent_slice (i := 20) (k := 4) nearEightLargeSecondNearBlock153Head5
    (nearEightLargeSecondNearBlock153Tail))))))

theorem nearEightLargeSecondNearBlock154Head0 :
    ((squareSecondNearHeads154.drop 0).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 574669824898593973831 ([421232720687428272127,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 527497616439822516223, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock154Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock154Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock154Head1SplitS2
    (nearEightLargeSecondNearBlock154Head1SplitTail)))

theorem nearEightLargeSecondNearBlock154Head1 :
    ((squareSecondNearHeads154.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads154.drop 3).take 1 = [(421232720687428272127, 527497616439822516223, 574669824898593973831)])
    nearEightLargeSecondNearBlock154Head1Split

theorem nearEightLargeSecondNearBlock154Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock154Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 527497616439822516223 648147725985517666303 ([421232720687428272127,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
