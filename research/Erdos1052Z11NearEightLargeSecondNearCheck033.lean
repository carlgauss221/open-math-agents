import Erdos1052Z11NearEightLargeSecondNearCheck033Part00
import Erdos1052Z11NearEightLargeSecondNearCheck033Part01
import Erdos1052Z11NearEightLargeSecondNearCheck033Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck032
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

theorem nearEightLargeSecondNearBlock59Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1545350439897193424527 ([177917354031751407391,421232720687428272127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock59Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock59Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock59Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock59Head1SplitS3
    (nearEightLargeSecondNearBlock59Head1SplitTail))))

theorem nearEightLargeSecondNearBlock59Head1 :
    ((squareSecondNearHeads59.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads59.drop 1).take 1 = [(177917354031751407391, 421232720687428272127, 1545350439897193424527)])
    nearEightLargeSecondNearBlock59Head1Split

theorem nearEightLargeSecondNearBlock59Tail :
    (squareSecondNearHeads59.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59 :
    squareSecondNearHeads59.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock59Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock59Head1
    (nearEightLargeSecondNearBlock59Tail))

theorem nearEightLargeSecondNearBlock60Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1729323243444820508671 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock60Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock60Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock60Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock60Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock60Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock60Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock60Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1684930904856882839551 1994594657339799240703 (extendProducts ([177917354031751407391,421232720687428272127,1684930904856882839551].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
