import Erdos1052Z11NearEightLargeSecondNearCheck042Part00
import Erdos1052Z11NearEightLargeSecondNearCheck042Part01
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

theorem nearEightLargeSecondNearBlock75Head2SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1371287748987116736511 ([177917354031751407391,574669824898593973831,1371287748987116736511].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 574669824898593973831, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock75Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock75Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondNearBlock75Head2SplitS2
    (nearEightLargeSecondNearBlock75Head2SplitTail)))

theorem nearEightLargeSecondNearBlock75Head2 :
    ((squareSecondNearHeads75.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads75.drop 2).take 1 = [(177917354031751407391, 574669824898593973831, 1371287748987116736511)])
    nearEightLargeSecondNearBlock75Head2Split

theorem nearEightLargeSecondNearBlock75Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1534538522631621049663 ([177917354031751407391,574669824898593973831,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1534538522631621049663 ([177917354031751407391,574669824898593973831,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1534538522631621049663 ([177917354031751407391,574669824898593973831,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1534538522631621049663 ([177917354031751407391,574669824898593973831,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head3SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1534538522631621049663 ([177917354031751407391,574669824898593973831,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)).drop 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1534538522631621049663 ([177917354031751407391,574669824898593973831,1534538522631621049663].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 574669824898593973831, 1534538522631621049663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock75Head3SplitS0
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondNearBlock75Head3SplitS1
    (nearEightLargeSecondNearBlock75Head3SplitTail))

theorem nearEightLargeSecondNearBlock75Head3 :
    ((squareSecondNearHeads75.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads75.drop 3).take 1 = [(177917354031751407391, 574669824898593973831, 1534538522631621049663)])
    nearEightLargeSecondNearBlock75Head3Split

theorem nearEightLargeSecondNearBlock75Head4 :
    ((squareSecondNearHeads75.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75Tail :
    (squareSecondNearHeads75.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock75 :
    squareSecondNearHeads75.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock75Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock75Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock75Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock75Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock75Head4
    (nearEightLargeSecondNearBlock75Tail)))))

theorem nearEightLargeSecondNearBlock76Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 1149339649797187947661 ([177917354031751407391,574669824898593973831,1149339649797187947661].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
