import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck043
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

theorem nearEightLargeSecondNearBlock78Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 1729323243444820508671 (extendProducts ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear) 1729323243444820508671) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock78Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock78Head0SplitS6SplitT1
    (nearEightLargeSecondNearBlock78Head0SplitS6SplitTail))

theorem nearEightLargeSecondNearBlock78Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 6).take 1 = [1729323243444820508671])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock78Head0SplitS6Split)

theorem nearEightLargeSecondNearBlock78Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 921302829984080986111 ([177917354031751407391,648147725985517666303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 648147725985517666303, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondNearBlock78Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondNearBlock78Head0SplitS8
    (nearEightLargeSecondNearBlock78Head0SplitTail)))))))))

theorem nearEightLargeSecondNearBlock78Head0 :
    ((squareSecondNearHeads78.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads78.drop 0).take 1 = [(177917354031751407391, 648147725985517666303, 921302829984080986111)])
    nearEightLargeSecondNearBlock78Head0Split

theorem nearEightLargeSecondNearBlock78Tail :
    (squareSecondNearHeads78.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock78 :
    squareSecondNearHeads78.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock78Head0
    (nearEightLargeSecondNearBlock78Tail)

theorem nearEightLargeSecondNearBlock79Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 4).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock79Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 942757631008264484863 (extendProducts ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock79Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondNearBlock79Head0SplitS0SplitT1
    (nearEightLargeSecondNearBlock79Head0SplitS0SplitTail))

theorem nearEightLargeSecondNearBlock79Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 648147725985517666303 935394667426513682431 ([177917354031751407391,648147725985517666303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock79Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
