import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck061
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

theorem nearEightLargeSecondNearBlock109Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 4).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)).drop 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 3011361496229313396223 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock109Head0SplitS2SplitT0
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondNearBlock109Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock109Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock109Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock109Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock109Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock109Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock109Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock109Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock109Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock109Head0SplitS4
    (nearEightLargeSecondNearBlock109Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock109Head0 :
    ((squareSecondNearHeads109.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads109.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 487300670404803166207)])
    nearEightLargeSecondNearBlock109Head0Split

theorem nearEightLargeSecondNearBlock109Tail :
    (squareSecondNearHeads109.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109 :
    squareSecondNearHeads109.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock109Head0
    (nearEightLargeSecondNearBlock109Tail)

theorem nearEightLargeSecondNearBlock110Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1534538522631621049663 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
