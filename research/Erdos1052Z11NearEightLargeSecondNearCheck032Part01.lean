import Erdos1052Z11NearEightLargeSecondNearCheck032Part00
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck031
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

theorem nearEightLargeSecondNearBlock57Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 6).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock57Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock57Head0SplitS0SplitT1
    (all_of_parent_slice (i := 6) (k := 6) nearEightLargeSecondNearBlock57Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock57Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock57Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock57Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock57Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondNearBlock57Head0SplitS2SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondNearBlock57Head0SplitS2SplitT1
    (nearEightLargeSecondNearBlock57Head0SplitS2SplitTail))

theorem nearEightLargeSecondNearBlock57Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock57Head0SplitS2Split)

theorem nearEightLargeSecondNearBlock57Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1197513616878056488663 ([177917354031751407391,421232720687428272127,1197513616878056488663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock57Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock57Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock57Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock57Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondNearBlock57Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeSecondNearBlock57Head0SplitS5
    (nearEightLargeSecondNearBlock57Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock57Head0 :
    ((squareSecondNearHeads57.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads57.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 1197513616878056488663)])
    nearEightLargeSecondNearBlock57Head0Split

theorem nearEightLargeSecondNearBlock57Tail :
    (squareSecondNearHeads57.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock57 :
    squareSecondNearHeads57.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock57Head0
    (nearEightLargeSecondNearBlock57Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
