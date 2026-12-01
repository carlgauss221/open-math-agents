import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck036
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

theorem nearEightLargeSecondNearBlock66Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1371287748987116736511 ([177917354031751407391,487300670404803166207,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock66Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock66Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock66Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock66Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock66Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock66Head0SplitS5
    (nearEightLargeSecondNearBlock66Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock66Head0 :
    ((squareSecondNearHeads66.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads66.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 1371287748987116736511)])
    nearEightLargeSecondNearBlock66Head0Split

theorem nearEightLargeSecondNearBlock66Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1545350439897193424527 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock66Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock66Head1SplitS0SplitT1
    (nearEightLargeSecondNearBlock66Head1SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock66Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock66Head1SplitS0Split)

theorem nearEightLargeSecondNearBlock66Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock66Head1SplitS1SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondNearBlock66Head1SplitS1SplitT1
    (nearEightLargeSecondNearBlock66Head1SplitS1SplitTail))

theorem nearEightLargeSecondNearBlock66Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock66Head1SplitS1Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
