import Erdos1052Z11NearEightLargeSecondNearCheck041Part00
import Erdos1052Z11NearEightLargeSecondNearCheck041Part01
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

theorem nearEightLargeSecondNearBlock74Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 2).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 1994594657339799240703 (extendProducts ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear) 1994594657339799240703) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock74Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock74Head0SplitS0SplitT1
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondNearBlock74Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock74Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock74Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1994594657339799240703])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock74Head0SplitS0Split)

theorem nearEightLargeSecondNearBlock74Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 574669824898593973831 648147725985517666303 ([177917354031751407391,574669824898593973831,648147725985517666303].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock74Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 574669824898593973831, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock74Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock74Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeSecondNearBlock74Head0SplitS2
    (nearEightLargeSecondNearBlock74Head0SplitTail)))

theorem nearEightLargeSecondNearBlock74Head0 :
    ((squareSecondNearHeads74.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads74.drop 0).take 1 = [(177917354031751407391, 574669824898593973831, 648147725985517666303)])
    nearEightLargeSecondNearBlock74Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
