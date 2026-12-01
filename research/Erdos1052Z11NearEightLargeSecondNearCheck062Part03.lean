import Erdos1052Z11NearEightLargeSecondNearCheck062Part00
import Erdos1052Z11NearEightLargeSecondNearCheck062Part01
import Erdos1052Z11NearEightLargeSecondNearCheck062Part02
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

theorem nearEightLargeSecondNearBlock110Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock110Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock110Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock110Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock110Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock110Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock110Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 527497616439822516223 ([222800780807521697791,421232720687428272127,527497616439822516223].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 421232720687428272127, 527497616439822516223) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock110Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock110Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock110Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock110Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock110Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock110Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeSecondNearBlock110Head0SplitS6
    (nearEightLargeSecondNearBlock110Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock110Head0 :
    ((squareSecondNearHeads110.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads110.drop 0).take 1 = [(222800780807521697791, 421232720687428272127, 527497616439822516223)])
    nearEightLargeSecondNearBlock110Head0Split

theorem nearEightLargeSecondNearBlock110Tail :
    (squareSecondNearHeads110.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock110 :
    squareSecondNearHeads110.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock110Head0
    (nearEightLargeSecondNearBlock110Tail)

theorem nearEightLargeSecondNearBlock111Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 574669824898593973831 1371287748987116736511 (extendProducts ([222800780807521697791,421232720687428272127,574669824898593973831].foldl extendProducts nearFifthBaseSecondNear) 1371287748987116736511)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
