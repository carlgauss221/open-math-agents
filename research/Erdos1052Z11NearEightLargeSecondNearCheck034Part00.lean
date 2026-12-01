import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck033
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

theorem nearEightLargeSecondNearBlock60Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock60Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 9) nearEightLargeSecondNearBlock60Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock60Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock60Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock60Head0SplitS1Split)

theorem nearEightLargeSecondNearBlock60Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 1684930904856882839551) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock60Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock60Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock60Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock60Head0SplitS3
    (nearEightLargeSecondNearBlock60Head0SplitTail))))

theorem nearEightLargeSecondNearBlock60Head0 :
    ((squareSecondNearHeads60.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads60.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 1684930904856882839551)])
    nearEightLargeSecondNearBlock60Head0Split

theorem nearEightLargeSecondNearBlock60Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock60Head1SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeSecondNearBlock60Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock60Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock60Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock60Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock60Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1729323243444820508671 ([177917354031751407391,421232720687428272127,1729323243444820508671].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 1729323243444820508671) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock60Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock60Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock60Head1SplitS2
    (nearEightLargeSecondNearBlock60Head1SplitTail)))

theorem nearEightLargeSecondNearBlock60Head1 :
    ((squareSecondNearHeads60.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads60.drop 1).take 1 = [(177917354031751407391, 421232720687428272127, 1729323243444820508671)])
    nearEightLargeSecondNearBlock60Head1Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
