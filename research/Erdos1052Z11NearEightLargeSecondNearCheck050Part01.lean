import Erdos1052Z11NearEightLargeSecondNearCheck050Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck049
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

theorem nearEightLargeSecondNearBlock89Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 7).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1684930904856882839551 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock89Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock89Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondNearBlock89Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock89Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock89Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock89Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock89Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 1994594657339799240703 (extendProducts ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock89Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondNearBlock89Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock89Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock89Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock89Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock89Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 891203123142730227457 ([222800780807521697791,314422407899058274303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 314422407899058274303, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock89Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock89Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock89Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock89Head0SplitS3
    (nearEightLargeSecondNearBlock89Head0SplitTail))))

theorem nearEightLargeSecondNearBlock89Head0 :
    ((squareSecondNearHeads89.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads89.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 891203123142730227457)])
    nearEightLargeSecondNearBlock89Head0Split

theorem nearEightLargeSecondNearBlock89Tail :
    (squareSecondNearHeads89.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock89 :
    squareSecondNearHeads89.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock89Head0
    (nearEightLargeSecondNearBlock89Tail)

theorem nearEightLargeSecondNearBlock90Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
