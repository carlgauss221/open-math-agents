import Erdos1052Z11NearEightLargeSecondNearCheck088Part00
import Erdos1052Z11NearEightLargeSecondNearCheck088Part01
import Erdos1052Z11NearEightLargeSecondNearCheck088Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck087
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

theorem nearEightLargeSecondNearBlock150Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 574669824898593973831 ([383634630657928331263,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 574669824898593973831 ([383634630657928331263,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 574669824898593973831 ([383634630657928331263,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 574669824898593973831 ([383634630657928331263,487300670404803166207,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 487300670404803166207, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock150Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock150Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock150Head1SplitS2
    (nearEightLargeSecondNearBlock150Head1SplitTail)))

theorem nearEightLargeSecondNearBlock150Head1 :
    ((squareSecondNearHeads150.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads150.drop 1).take 1 = [(383634630657928331263, 487300670404803166207, 574669824898593973831)])
    nearEightLargeSecondNearBlock150Head1Split

theorem nearEightLargeSecondNearBlock150Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock150Head2SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 487300670404803166207 648147725985517666303 ([383634630657928331263,487300670404803166207,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
