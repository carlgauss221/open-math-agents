import Erdos1052Z11NearEightLargeSecondNearCheck072Part00
import Erdos1052Z11NearEightLargeSecondNearCheck072Part01
import Erdos1052Z11NearEightLargeSecondNearCheck072Part02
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

theorem nearEightLargeSecondNearBlock125Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 942757631008264484863 ([222800780807521697791,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 942757631008264484863 ([222800780807521697791,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 942757631008264484863 ([222800780807521697791,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 942757631008264484863 ([222800780807521697791,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 942757631008264484863 ([222800780807521697791,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 891203123142730227457 942757631008264484863 ([222800780807521697791,891203123142730227457,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 891203123142730227457, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock125Head2SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock125Head2SplitS1
    (nearEightLargeSecondNearBlock125Head2SplitTail))

theorem nearEightLargeSecondNearBlock125Head2 :
    ((squareSecondNearHeads125.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads125.drop 2).take 1 = [(222800780807521697791, 891203123142730227457, 942757631008264484863)])
    nearEightLargeSecondNearBlock125Head2Split

theorem nearEightLargeSecondNearBlock125Head3 :
    ((squareSecondNearHeads125.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head4 :
    ((squareSecondNearHeads125.drop 4).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head5 :
    ((squareSecondNearHeads125.drop 7).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock125Head6SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 921302829984080986111 935394667426513682431 ([222800780807521697791,921302829984080986111,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
