import Erdos1052Z11NearEightLargeSecondNearCheck061Part00
import Erdos1052Z11NearEightLargeSecondNearCheck061Part01
import Erdos1052Z11NearEightLargeSecondNearCheck061Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck060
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

theorem nearEightLargeSecondNearBlock108Head4 :
    ((squareSecondNearHeads108.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108Tail :
    (squareSecondNearHeads108.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock108 :
    squareSecondNearHeads108.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock108Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock108Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock108Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock108Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock108Head4
    (nearEightLargeSecondNearBlock108Tail)))))

theorem nearEightLargeSecondNearBlock109Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 2).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 1994594657339799240703 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock109Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock109Head0SplitS0SplitT1
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock109Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock109Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock109Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock109Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock109Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock109Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 2721148123422585257983 (extendProducts ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock109Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock109Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock109Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock109Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 421232720687428272127 487300670404803166207 ([222800780807521697791,421232720687428272127,487300670404803166207].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock109Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
