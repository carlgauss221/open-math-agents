import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck035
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

theorem nearEightLargeSecondNearBlock64Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 1729323243444820508671 (extendProducts ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondNearBlock64Head0SplitS3SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock64Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock64Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock64Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock64Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock64Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 935394667426513682431 ([177917354031751407391,487300670404803166207,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 487300670404803166207, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock64Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock64Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock64Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock64Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock64Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock64Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeSecondNearBlock64Head0SplitS6
    (nearEightLargeSecondNearBlock64Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock64Head0 :
    ((squareSecondNearHeads64.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads64.drop 0).take 1 = [(177917354031751407391, 487300670404803166207, 935394667426513682431)])
    nearEightLargeSecondNearBlock64Head0Split

theorem nearEightLargeSecondNearBlock64Tail :
    (squareSecondNearHeads64.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock64 :
    squareSecondNearHeads64.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock64Head0
    (nearEightLargeSecondNearBlock64Tail)

theorem nearEightLargeSecondNearBlock65Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock65Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 1534538522631621049663 (extendProducts ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondNearBlock65Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeSecondNearBlock65Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock65Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock65Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 487300670404803166207 942757631008264484863 ([177917354031751407391,487300670404803166207,942757631008264484863].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock65Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
