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

theorem nearEightLargeSecondNearBlock75Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 5).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 1149339649797187947661 (extendProducts ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock75Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeSecondNearBlock75Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock75Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock75Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock75Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock75Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 942757631008264484863 ([177917354031751407391,574669824898593973831,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 574669824898593973831, 942757631008264484863) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock75Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock75Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock75Head0SplitS2
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock75Head0SplitS3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondNearBlock75Head0SplitS4
    (nearEightLargeSecondNearBlock75Head0SplitTail)))))

theorem nearEightLargeSecondNearBlock75Head0 :
    ((squareSecondNearHeads75.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads75.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 942757631008264484863)])
    nearEightLargeSecondNearBlock75Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
