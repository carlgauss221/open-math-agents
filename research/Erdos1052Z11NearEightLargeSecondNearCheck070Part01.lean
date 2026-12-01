import Erdos1052Z11NearEightLargeSecondNearCheck070Part00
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

theorem nearEightLargeSecondNearBlock122Head2 :
    ((squareSecondNearHeads122.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 2).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head3SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 942757631008264484863 (extendProducts ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock122Head3SplitS1SplitT0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock122Head3SplitS1SplitT1
    (nearEightLargeSecondNearBlock122Head3SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock122Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock122Head3SplitS1Split)

theorem nearEightLargeSecondNearBlock122Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 574669824898593973831 648147725985517666303 ([222800780807521697791,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
