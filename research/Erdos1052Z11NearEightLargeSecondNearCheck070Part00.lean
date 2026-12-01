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

theorem nearEightLargeSecondNearBlock121Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 942757631008264484863 ([222800780807521697791,527497616439822516223,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 527497616439822516223, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock121Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock121Head3SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock121Head3SplitS2
    (nearEightLargeSecondNearBlock121Head3SplitTail)))

theorem nearEightLargeSecondNearBlock121Head3 :
    ((squareSecondNearHeads121.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads121.drop 3).take 1 = [(222800780807521697791, 527497616439822516223, 942757631008264484863)])
    nearEightLargeSecondNearBlock121Head3Split

theorem nearEightLargeSecondNearBlock121Tail :
    (squareSecondNearHeads121.drop 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock121 :
    squareSecondNearHeads121.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock121Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock121Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock121Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock121Head3
    (nearEightLargeSecondNearBlock121Tail))))

theorem nearEightLargeSecondNearBlock122Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 527497616439822516223 1197513616878056488663 ([222800780807521697791,527497616439822516223,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock122Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 527497616439822516223, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock122Head0SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock122Head0SplitS1
    (nearEightLargeSecondNearBlock122Head0SplitTail))

theorem nearEightLargeSecondNearBlock122Head0 :
    ((squareSecondNearHeads122.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads122.drop 0).take 1 = [(222800780807521697791, 527497616439822516223, 1197513616878056488663)])
    nearEightLargeSecondNearBlock122Head0Split

theorem nearEightLargeSecondNearBlock122Head1 :
    ((squareSecondNearHeads122.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
