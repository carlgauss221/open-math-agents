import Erdos1052Z11NearEightLargeSecondNearCheck065Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck064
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

theorem nearEightLargeSecondNearBlock114Head1SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 4).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock114Head1SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 4) nearEightLargeSecondNearBlock114Head1SplitS2SplitT1
    (nearEightLargeSecondNearBlock114Head1SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock114Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock114Head1SplitS2Split)

theorem nearEightLargeSecondNearBlock114Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 942757631008264484863 ([222800780807521697791,421232720687428272127,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock114Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock114Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock114Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock114Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock114Head1SplitS4
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondNearBlock114Head1SplitS5
    (nearEightLargeSecondNearBlock114Head1SplitTail))))))

theorem nearEightLargeSecondNearBlock114Head1 :
    ((squareSecondNearHeads114.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads114.drop 1).take 1 = [(222800780807521697791, 421232720687428272127, 942757631008264484863)])
    nearEightLargeSecondNearBlock114Head1Split

theorem nearEightLargeSecondNearBlock114Tail :
    (squareSecondNearHeads114.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock114 :
    squareSecondNearHeads114.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock114Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock114Head1
    (nearEightLargeSecondNearBlock114Tail))

theorem nearEightLargeSecondNearBlock115Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 1197513616878056488663 ([222800780807521697791,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
