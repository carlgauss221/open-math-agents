import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck050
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

theorem nearEightLargeSecondNearBlock90Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock90Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock90Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock90Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 921302829984080986111 ([222800780807521697791,314422407899058274303,921302829984080986111].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock90Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (222800780807521697791, 314422407899058274303, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock90Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock90Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock90Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock90Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock90Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeSecondNearBlock90Head0SplitS5
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeSecondNearBlock90Head0SplitS6
    (nearEightLargeSecondNearBlock90Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock90Head0 :
    ((squareSecondNearHeads90.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads90.drop 0).take 1 = [(222800780807521697791, 314422407899058274303, 921302829984080986111)])
    nearEightLargeSecondNearBlock90Head0Split

theorem nearEightLargeSecondNearBlock90Tail :
    (squareSecondNearHeads90.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock90 :
    squareSecondNearHeads90.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock90Head0
    (nearEightLargeSecondNearBlock90Tail)

theorem nearEightLargeSecondNearBlock91Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock91Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock91Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 5).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock91Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)).drop 13).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock91Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 1534538522631621049663 (extendProducts ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear) 1534538522631621049663) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock91Head0SplitS0SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeSecondNearBlock91Head0SplitS0SplitT1
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondNearBlock91Head0SplitS0SplitT2
    (nearEightLargeSecondNearBlock91Head0SplitS0SplitTail)))

theorem nearEightLargeSecondNearBlock91Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 222800780807521697791 314422407899058274303 935394667426513682431 ([222800780807521697791,314422407899058274303,935394667426513682431].foldl extendProducts nearFifthBaseSecondNear)).drop 0).take 1 = [1534538522631621049663])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock91Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
