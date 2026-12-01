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

theorem nearEightLargeSecondNearBlock58Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock58Head0SplitS5Split)

theorem nearEightLargeSecondNearBlock58Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock58Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1371287748987116736511 ([177917354031751407391,421232720687428272127,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock58Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 421232720687428272127, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock58Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock58Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock58Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock58Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock58Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock58Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeSecondNearBlock58Head0SplitS6
    (nearEightLargeSecondNearBlock58Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock58Head0 :
    ((squareSecondNearHeads58.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads58.drop 0).take 1 = [(177917354031751407391, 421232720687428272127, 1371287748987116736511)])
    nearEightLargeSecondNearBlock58Head0Split

theorem nearEightLargeSecondNearBlock58Tail :
    (squareSecondNearHeads58.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock58 :
    squareSecondNearHeads58.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock58Head0
    (nearEightLargeSecondNearBlock58Tail)

theorem nearEightLargeSecondNearBlock59Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock59Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondNearBlock59Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock59Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock59Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock59Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock59Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock59Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock59Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock59Head0SplitS1SplitT1
    (nearEightLargeSecondNearBlock59Head0SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock59Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 421232720687428272127 1534538522631621049663 ([177917354031751407391,421232720687428272127,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock59Head0SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
