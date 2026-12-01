import Erdos1052Z11NearEightLargeSecondNearCheck090Part00
import Erdos1052Z11NearEightLargeSecondNearCheck090Part01
import Erdos1052Z11NearEightLargeSecondNearCheck090Part02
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

theorem nearEightLargeSecondNearBlock153Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 574669824898593973831 ([421232720687428272127,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock153Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondNearBlock153Head2SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock153Head2SplitS2
    (nearEightLargeSecondNearBlock153Head2SplitTail)))

theorem nearEightLargeSecondNearBlock153Head2 :
    ((squareSecondNearHeads153.drop 17).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads153.drop 17).take 1 = [(421232720687428272127, 487300670404803166207, 574669824898593973831)])
    nearEightLargeSecondNearBlock153Head2Split

theorem nearEightLargeSecondNearBlock153Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 421232720687428272127 487300670404803166207 648147725985517666303 ([421232720687428272127,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock153Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (421232720687428272127, 487300670404803166207, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock153Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock153Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock153Head3SplitS2
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondNearBlock153Head3SplitS3
    (nearEightLargeSecondNearBlock153Head3SplitTail))))

theorem nearEightLargeSecondNearBlock153Head3 :
    ((squareSecondNearHeads153.drop 18).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads153.drop 18).take 1 = [(421232720687428272127, 487300670404803166207, 648147725985517666303)])
    nearEightLargeSecondNearBlock153Head3Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
