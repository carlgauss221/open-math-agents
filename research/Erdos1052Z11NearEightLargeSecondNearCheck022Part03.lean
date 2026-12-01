import Erdos1052Z11NearEightLargeSecondNearCheck022Part00
import Erdos1052Z11NearEightLargeSecondNearCheck022Part01
import Erdos1052Z11NearEightLargeSecondNearCheck022Part02
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondNearCheck021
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

theorem nearEightLargeSecondNearBlock40Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 2).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 8439961874473915773151 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondNearBlock40Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 8) nearEightLargeSecondNearBlock40Head0SplitS3SplitT1
    (nearEightLargeSecondNearBlock40Head0SplitS3SplitTail))

theorem nearEightLargeSecondNearBlock40Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 3).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock40Head0SplitS3Split)

theorem nearEightLargeSecondNearBlock40Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 9803234355530954362111 (extendProducts ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondNearBlock40Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondNearBlock40Head0SplitS4SplitT1
    (nearEightLargeSecondNearBlock40Head0SplitS4SplitTail))

theorem nearEightLargeSecondNearBlock40Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 4).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondNearBlock40Head0SplitS4Split)

theorem nearEightLargeSecondNearBlock40Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0SplitTail :
    ((squareFourthChoices 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 177917354031751407391 342821937246779184127 1545350439897193424527 ([177917354031751407391,342821937246779184127,1545350439897193424527].foldl extendProducts nearFifthBaseSecondNear)) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear (177917354031751407391, 342821937246779184127, 1545350439897193424527) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock40Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondNearBlock40Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondNearBlock40Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondNearBlock40Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondNearBlock40Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondNearBlock40Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondNearBlock40Head0SplitS6
    (nearEightLargeSecondNearBlock40Head0SplitTail)))))))

theorem nearEightLargeSecondNearBlock40Head0 :
    ((squareSecondNearHeads40.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondNearHeads40.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1545350439897193424527)])
    nearEightLargeSecondNearBlock40Head0Split

theorem nearEightLargeSecondNearBlock40Tail :
    (squareSecondNearHeads40.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  decide +kernel

theorem nearEightLargeSecondNearBlock40 :
    squareSecondNearHeads40.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 25364273089539473407 nearFifthBaseSecondNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondNearBlock40Head0
    (nearEightLargeSecondNearBlock40Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
