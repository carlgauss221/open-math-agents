import Erdos1052Z11NearEightLargeSecondNearCheck089Part00
import Erdos1052Z11NearEightLargeSecondNearCheck089Part01
import Erdos1052Z11NearEightLargeSecondNearCheck089Part02
import Erdos1052Z11NearEightLargeSecondNearCheck089Part03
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

theorem nearEightLargeSecondNearBlock151Head6SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head6SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 383634630657928331263 574669824898593973831 648147725985517666303 ([383634630657928331263,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (383634630657928331263, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock151Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock151Head6SplitS1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock151Head6SplitS2
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondNearBlock151Head6SplitS3
    (nearEightLargeSecondNearBlock151Head6SplitTail))))

theorem nearEightLargeSecondNearBlock151Head6 :
    ((squareSecondNearHeads151.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads151.drop 11).take 1 = [(383634630657928331263, 574669824898593973831, 648147725985517666303)])
    nearEightLargeSecondNearBlock151Head6Split

theorem nearEightLargeSecondNearBlock151Tail :
    (squareSecondNearHeads151.drop 12).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock151 :
    squareSecondNearHeads151.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock151Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock151Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock151Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock151Head3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock151Head4
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondNearBlock151Head5
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock151Head6
    (nearEightLargeSecondNearBlock151Tail)))))))

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
