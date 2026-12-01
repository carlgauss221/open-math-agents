import Erdos1052Z11NearEightLargeSecondNearCheck042Part00
import Erdos1052Z11NearEightLargeSecondNearCheck042Part01
import Erdos1052Z11NearEightLargeSecondNearCheck042Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck041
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

theorem nearEightLargeSecondNearBlock76Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 1684930904856882839551 (extendProducts ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock76Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeSecondNearBlock76Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock76Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock76Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock76Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock76Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 574669824898593973831, 1149339649797187947661) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock76Head0SplitS0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock76Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock76Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock76Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock76Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondNearBlock76Head0SplitS5
    (nearEightLargeSecondNearBlock76Head0SplitTail))))))

theorem nearEightLargeSecondNearBlock76Head0 :
    ((squareSecondNearHeads76.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads76.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 1149339649797187947661)])
    nearEightLargeSecondNearBlock76Head0Split

theorem nearEightLargeSecondNearBlock76Tail :
    (squareSecondNearHeads76.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock76 :
    squareSecondNearHeads76.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock76Head0
    (nearEightLargeSecondNearBlock76Tail)

theorem nearEightLargeSecondNearBlock77Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 891203123142730227457 921302829984080986111 (extendProducts ([177917354031751407391,648147725985517666303,891203123142730227457].foldl extendProducts nearFifthBaseSecondNear) 921302829984080986111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
