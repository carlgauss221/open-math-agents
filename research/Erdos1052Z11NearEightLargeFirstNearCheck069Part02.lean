import Erdos1052Z11NearEightLargeFirstNearCheck069Part00
import Erdos1052Z11NearEightLargeFirstNearCheck069Part01
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstNearHeads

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

theorem nearEightLargeFirstNearBlock112Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 2).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS3SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 8439961874473915773151 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock112Head0SplitS3SplitT0
    (all_of_parent_slice (i := 2) (k := 3) nearEightLargeFirstNearBlock112Head0SplitS3SplitT1
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock112Head0SplitS3SplitT2
    (nearEightLargeFirstNearBlock112Head0SplitS3SplitTail)))

theorem nearEightLargeFirstNearBlock112Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock112Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock112Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 9803234355530954362111 (extendProducts ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear) 9803234355530954362111) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock112Head0SplitS4SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock112Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock112Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock112Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [9803234355530954362111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock112Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock112Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 498650091216252698623 648147725985517666303 ([177917354031751407391,498650091216252698623,648147725985517666303].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 498650091216252698623, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock112Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock112Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock112Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock112Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock112Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock112Head0SplitS5
    (all_of_parent_slice (i := 10) (k := 2) nearEightLargeFirstNearBlock112Head0SplitS6
    (nearEightLargeFirstNearBlock112Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock112Head0 :
    ((squareFirstNearHeads112.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads112.drop 0).take 1 = [(177917354031751407391, 498650091216252698623, 648147725985517666303)])
    nearEightLargeFirstNearBlock112Head0Split

theorem nearEightLargeFirstNearBlock112Tail :
    (squareFirstNearHeads112.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock112 :
    squareFirstNearHeads112.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock112Head0
    (nearEightLargeFirstNearBlock112Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
