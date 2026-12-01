import Erdos1052Z11NearEightLargeSecondNearCheck089Part00
import Erdos1052Z11NearEightLargeSecondNearCheck089Part01
import Erdos1052Z11NearEightLargeSecondNearCheck089Part02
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

theorem nearEightLargeSecondNearBlock151Head3 :
    ((squareSecondNearHeads151.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head4 :
    ((squareSecondNearHeads151.drop 4).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head5 :
    ((squareSecondNearHeads151.drop 7).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head6SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head6SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head6SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
