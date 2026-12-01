import Erdos1052Z11NearEightLargeSecondNearCheck070Part00
import Erdos1052Z11NearEightLargeSecondNearCheck070Part01
import Erdos1052Z11NearEightLargeSecondNearCheck070Part02
import Erdos1052Z11NearEightLargeSecondNearCheck070Part03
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

theorem nearEightLargeSecondNearBlock123Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 942757631008264484863 ([222800780807521697791,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock123Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 574669824898593973831, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock123Head0SplitS0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock123Head0SplitS1
    (nearEightLargeSecondNearBlock123Head0SplitTail))

theorem nearEightLargeSecondNearBlock123Head0 :
    ((squareSecondNearHeads123.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads123.drop 0).take 1 = [(222800780807521697791, 574669824898593973831, 942757631008264484863)])
    nearEightLargeSecondNearBlock123Head0Split

theorem nearEightLargeSecondNearBlock123Head1 :
    ((squareSecondNearHeads123.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
