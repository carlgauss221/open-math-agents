import Erdos1052Z11NearEightLargeSecondNearCheck075Part00
import Erdos1052Z11NearEightLargeSecondNearCheck075Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck074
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

theorem nearEightLargeSecondNearBlock130Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 ([314422407899058274303,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 1).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 ([314422407899058274303,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 ([314422407899058274303,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 ([314422407899058274303,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head1SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 ([314422407899058274303,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 921302829984080986111 ([314422407899058274303,342821937246779184127,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 342821937246779184127, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock130Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeSecondNearBlock130Head1SplitS1
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondNearBlock130Head1SplitS2
    (nearEightLargeSecondNearBlock130Head1SplitTail)))

theorem nearEightLargeSecondNearBlock130Head1 :
    ((squareSecondNearHeads130.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads130.drop 1).take 1 = [(314422407899058274303, 342821937246779184127, 921302829984080986111)])
    nearEightLargeSecondNearBlock130Head1Split

theorem nearEightLargeSecondNearBlock130Head2SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 ([314422407899058274303,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 ([314422407899058274303,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head2SplitS1 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 ([314422407899058274303,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 ([314422407899058274303,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head2SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 ([314422407899058274303,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 314422407899058274303 342821937246779184127 935394667426513682431 ([314422407899058274303,342821937246779184127,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (314422407899058274303, 342821937246779184127, 935394667426513682431) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock130Head2SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeSecondNearBlock130Head2SplitS1
    (nearEightLargeSecondNearBlock130Head2SplitTail))

theorem nearEightLargeSecondNearBlock130Head2 :
    ((squareSecondNearHeads130.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads130.drop 2).take 1 = [(314422407899058274303, 342821937246779184127, 935394667426513682431)])
    nearEightLargeSecondNearBlock130Head2Split

theorem nearEightLargeSecondNearBlock130Head3 :
    ((squareSecondNearHeads130.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Head4 :
    ((squareSecondNearHeads130.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130Tail :
    (squareSecondNearHeads130.drop 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock130 :
    squareSecondNearHeads130.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock130Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock130Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock130Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock130Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock130Head4
    (nearEightLargeSecondNearBlock130Tail)))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
