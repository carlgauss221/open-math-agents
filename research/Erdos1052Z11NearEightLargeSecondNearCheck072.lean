import Erdos1052Z11NearEightLargeSecondNearCheck072Part00
import Erdos1052Z11NearEightLargeSecondNearCheck072Part01
import Erdos1052Z11NearEightLargeSecondNearCheck072Part02
import Erdos1052Z11NearEightLargeSecondNearCheck072Part03
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck071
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

theorem nearEightLargeSecondNearBlock125Head6SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head6SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head6SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head6Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 921302829984080986111, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock125Head6SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeSecondNearBlock125Head6SplitS1
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock125Head6SplitS2
    (nearEightLargeSecondNearBlock125Head6SplitTail)))

theorem nearEightLargeSecondNearBlock125Head6 :
    ((squareSecondNearHeads125.drop 11).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads125.drop 11).take 1 = [(222800780807521697791, 921302829984080986111, 935394667426513682431)])
    nearEightLargeSecondNearBlock125Head6Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
