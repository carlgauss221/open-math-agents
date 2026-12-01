import Erdos1052Z11NearEightLargeSecondNearCheck052Part00
import Erdos1052Z11NearEightLargeSecondNearCheck052Part01
import Erdos1052Z11NearEightLargeSecondNearCheck052Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck051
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

theorem nearEightLargeSecondNearBlock93Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1534538522631621049663 ([222800780807521697791,314422407899058274303,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 314422407899058274303, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock93Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock93Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 6) nearEightLargeSecondNearBlock93Head2SplitS2
    (nearEightLargeSecondNearBlock93Head2SplitTail)))

theorem nearEightLargeSecondNearBlock93Head2 :
    ((squareSecondNearHeads93.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads93.drop 2).take 1 = [(222800780807521697791, 314422407899058274303, 1534538522631621049663)])
    nearEightLargeSecondNearBlock93Head2Split

theorem nearEightLargeSecondNearBlock93Tail :
    (squareSecondNearHeads93.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock93 :
    squareSecondNearHeads93.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock93Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock93Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock93Head2
    (nearEightLargeSecondNearBlock93Tail)))

theorem nearEightLargeSecondNearBlock94Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock94Head0SplitS0SplitT0
    (nearEightLargeSecondNearBlock94Head0SplitS0SplitTail)

theorem nearEightLargeSecondNearBlock94Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock94Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock94Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 1684930904856882839551 ([222800780807521697791,314422407899058274303,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock94Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 314422407899058274303, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock94Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeSecondNearBlock94Head0SplitS1
    (nearEightLargeSecondNearBlock94Head0SplitTail))

theorem nearEightLargeSecondNearBlock94Head0 :
    ((squareSecondNearHeads94.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads94.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 1684930904856882839551)])
    nearEightLargeSecondNearBlock94Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
