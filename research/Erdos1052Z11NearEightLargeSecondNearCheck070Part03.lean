import Erdos1052Z11NearEightLargeSecondNearCheck070Part00
import Erdos1052Z11NearEightLargeSecondNearCheck070Part01
import Erdos1052Z11NearEightLargeSecondNearCheck070Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck069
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

theorem nearEightLargeSecondNearBlock122Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head4SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head4SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 921302829984080986111 ([222800780807521697791,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 574669824898593973831, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock122Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 7) nearEightLargeSecondNearBlock122Head4SplitS1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock122Head4SplitS2
    (nearEightLargeSecondNearBlock122Head4SplitTail)))

theorem nearEightLargeSecondNearBlock122Head4 :
    ((squareSecondNearHeads122.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads122.drop 9).take 1 = [(222800780807521697791, 574669824898593973831, 921302829984080986111)])
    nearEightLargeSecondNearBlock122Head4Split

theorem nearEightLargeSecondNearBlock122Tail :
    (squareSecondNearHeads122.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122 :
    squareSecondNearHeads122.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock122Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock122Head1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock122Head2
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock122Head3
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondNearBlock122Head4
    (nearEightLargeSecondNearBlock122Tail)))))

theorem nearEightLargeSecondNearBlock123Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
