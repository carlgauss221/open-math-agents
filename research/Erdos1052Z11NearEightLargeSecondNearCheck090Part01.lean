import Erdos1052Z11NearEightLargeSecondNearCheck090Part00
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

theorem nearEightLargeSecondNearBlock152Head4 :
    ((squareSecondNearHeads152.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head5 :
    ((squareSecondNearHeads152.drop 11).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Head6 :
    ((squareSecondNearHeads152.drop 18).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152Tail :
    (squareSecondNearHeads152.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock152 :
    squareSecondNearHeads152.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock152Head0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondNearBlock152Head1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock152Head2
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock152Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock152Head4
    (all_of_parent_slice (i := 11) (k := 7) nearEightLargeSecondNearBlock152Head5
    (all_of_parent_slice (i := 18) (k := 6) nearEightLargeSecondNearBlock152Head6
    (nearEightLargeSecondNearBlock152Tail)))))))

theorem nearEightLargeSecondNearBlock153Head0 :
    ((squareSecondNearHeads153.drop 0).take 16).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 527497616439822516223 ([421232720687428272127,487300670404803166207,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
