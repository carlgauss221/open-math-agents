import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck088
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

theorem nearEightLargeSecondNearBlock150Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 891203123142730227457 ([383634630657928331263,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 891203123142730227457 ([383634630657928331263,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 891203123142730227457 ([383634630657928331263,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 891203123142730227457 ([383634630657928331263,487300670404803166207,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 487300670404803166207, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock150Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 8) nearEightLargeSecondNearBlock150Head3SplitS1
    (nearEightLargeSecondNearBlock150Head3SplitTail))

theorem nearEightLargeSecondNearBlock150Head3 :
    ((squareSecondNearHeads150.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads150.drop 3).take 1 = [(383634630657928331263, 487300670404803166207, 891203123142730227457)])
    nearEightLargeSecondNearBlock150Head3Split

theorem nearEightLargeSecondNearBlock150Head4 :
    ((squareSecondNearHeads150.drop 4).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head5 :
    ((squareSecondNearHeads150.drop 5).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Tail :
    (squareSecondNearHeads150.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150 :
    squareSecondNearHeads150.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock150Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock150Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock150Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock150Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock150Head4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock150Head5
    (nearEightLargeSecondNearBlock150Tail))))))

theorem nearEightLargeSecondNearBlock151Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 527497616439822516223 574669824898593973831 ([383634630657928331263,527497616439822516223,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
