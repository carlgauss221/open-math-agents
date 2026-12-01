import Erdos1052Z11NearEightLargeSecondNearCheck037Part00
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

theorem nearEightLargeSecondNearBlock66Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1534538522631621049663 ([177917354031751407391,487300670404803166207,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock66Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock66Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock66Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock66Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock66Head1SplitS4
    (nearEightLargeSecondNearBlock66Head1SplitTail)))))

theorem nearEightLargeSecondNearBlock66Head1 :
    ((squareSecondNearHeads66.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads66.drop 1).take 1 = [(177917354031751407391, 487300670404803166207, 1534538522631621049663)])
    nearEightLargeSecondNearBlock66Head1Split

theorem nearEightLargeSecondNearBlock66Tail :
    (squareSecondNearHeads66.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock66 :
    squareSecondNearHeads66.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock66Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock66Head1
    (nearEightLargeSecondNearBlock66Tail))

theorem nearEightLargeSecondNearBlock67Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock67Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 1684930904856882839551 (extendProducts ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock67Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock67Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock67Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock67Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 1545350439897193424527 ([177917354031751407391,487300670404803166207,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock67Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
