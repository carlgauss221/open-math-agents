import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck072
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

theorem nearEightLargeSecondNearBlock125Head7SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head7SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head7SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 942757631008264484863 ([222800780807521697791,921302829984080986111,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head7Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 921302829984080986111, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock125Head7SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock125Head7SplitS1
    (nearEightLargeSecondNearBlock125Head7SplitTail))

theorem nearEightLargeSecondNearBlock125Head7 :
    ((squareSecondNearHeads125.drop 12).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads125.drop 12).take 1 = [(222800780807521697791, 921302829984080986111, 942757631008264484863)])
    nearEightLargeSecondNearBlock125Head7Split

theorem nearEightLargeSecondNearBlock125Head8 :
    ((squareSecondNearHeads125.drop 13).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head9 :
    ((squareSecondNearHeads125.drop 14).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head10SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 935394667426513682431 942757631008264484863 ([222800780807521697791,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 935394667426513682431 942757631008264484863 ([222800780807521697791,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head10SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 935394667426513682431 942757631008264484863 ([222800780807521697791,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 935394667426513682431 942757631008264484863 ([222800780807521697791,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head10SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 935394667426513682431 942757631008264484863 ([222800780807521697791,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 935394667426513682431 942757631008264484863 ([222800780807521697791,935394667426513682431,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head10Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 935394667426513682431, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock125Head10SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock125Head10SplitS1
    (nearEightLargeSecondNearBlock125Head10SplitTail))

theorem nearEightLargeSecondNearBlock125Head10 :
    ((squareSecondNearHeads125.drop 20).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads125.drop 20).take 1 = [(222800780807521697791, 935394667426513682431, 942757631008264484863)])
    nearEightLargeSecondNearBlock125Head10Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
