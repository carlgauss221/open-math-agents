import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck091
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

theorem nearEightLargeSecondNearBlock155Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head4SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 487300670404803166207 527497616439822516223 648147725985517666303 ([487300670404803166207,527497616439822516223,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (487300670404803166207, 527497616439822516223, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock155Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondNearBlock155Head4SplitS1
    (nearEightLargeSecondNearBlock155Head4SplitTail))

theorem nearEightLargeSecondNearBlock155Head4 :
    ((squareSecondNearHeads155.drop 22).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads155.drop 22).take 1 = [(487300670404803166207, 527497616439822516223, 648147725985517666303)])
    nearEightLargeSecondNearBlock155Head4Split

theorem nearEightLargeSecondNearBlock155Head5 :
    ((squareSecondNearHeads155.drop 23).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155Tail :
    (squareSecondNearHeads155.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock155 :
    squareSecondNearHeads155.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock155Head0
    (all_of_parent_slice (i := 2) (k := 11) nearEightLargeSecondNearBlock155Head1
    (all_of_parent_slice (i := 13) (k := 8) nearEightLargeSecondNearBlock155Head2
    (all_of_parent_slice (i := 21) (k := 1) nearEightLargeSecondNearBlock155Head3
    (all_of_parent_slice (i := 22) (k := 1) nearEightLargeSecondNearBlock155Head4
    (all_of_parent_slice (i := 23) (k := 1) nearEightLargeSecondNearBlock155Head5
    (nearEightLargeSecondNearBlock155Tail))))))

theorem nearEightLargeSecondNearBlock156Head0 :
    ((squareSecondNearHeads156.drop 0).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock156Head1 :
    ((squareSecondNearHeads156.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock156Head2 :
    ((squareSecondNearHeads156.drop 9).take 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock156Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock156Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock156Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 527497616439822516223 574669824898593973831 648147725985517666303 ([527497616439822516223,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock156Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (527497616439822516223, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondNearBlock156Head3SplitS0
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock156Head3SplitS1
    (nearEightLargeSecondNearBlock156Head3SplitTail))

theorem nearEightLargeSecondNearBlock156Head3 :
    ((squareSecondNearHeads156.drop 21).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads156.drop 21).take 1 = [(527497616439822516223, 574669824898593973831, 648147725985517666303)])
    nearEightLargeSecondNearBlock156Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
