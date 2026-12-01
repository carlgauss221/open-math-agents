import Erdos1052Z11NearEightLargeSecondNearCheck041Part00
import Erdos1052Z11NearEightLargeSecondNearCheck041Part01
import Erdos1052Z11NearEightLargeSecondNearCheck041Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck040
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

theorem nearEightLargeSecondNearBlock74Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1SplitS2SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 11).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock74Head1SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondNearBlock74Head1SplitS2SplitT1
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondNearBlock74Head1SplitS2SplitT2
    (nearEightLargeSecondNearBlock74Head1SplitS2SplitTail)))

theorem nearEightLargeSecondNearBlock74Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock74Head1SplitS2Split)

theorem nearEightLargeSecondNearBlock74Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 921302829984080986111 ([177917354031751407391,574669824898593973831,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 574669824898593973831, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock74Head1SplitS0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock74Head1SplitS1
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock74Head1SplitS2
    (nearEightLargeSecondNearBlock74Head1SplitTail)))

theorem nearEightLargeSecondNearBlock74Head1 :
    ((squareSecondNearHeads74.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads74.drop 1).take 1 = [(177917354031751407391, 574669824898593973831, 921302829984080986111)])
    nearEightLargeSecondNearBlock74Head1Split

theorem nearEightLargeSecondNearBlock74Tail :
    (squareSecondNearHeads74.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74 :
    squareSecondNearHeads74.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock74Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock74Head1
    (nearEightLargeSecondNearBlock74Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
