import Erdos1052Z11NearEightLargeFirstNearCheck045Part00
import Erdos1052Z11NearEightLargeFirstNearCheck044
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

theorem nearEightLargeFirstNearBlock74Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842034530097485311 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842034530097485311) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeFirstNearBlock74Head0SplitS3SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstNearBlock74Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock74Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock74Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [45546842034530097485311])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock74Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock74Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 8).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 45546842632128360292351 (extendProducts ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeFirstNearBlock74Head0SplitS4SplitT0
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock74Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock74Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [45546842632128360292351])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock74Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock74Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 177917354031751407391 342821937246779184127 1197513616878056488663 ([177917354031751407391,342821937246779184127,1197513616878056488663].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (177917354031751407391, 342821937246779184127, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock74Head0SplitS5
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstNearBlock74Head0SplitS6
    (nearEightLargeFirstNearBlock74Head0SplitTail)))))))

theorem nearEightLargeFirstNearBlock74Head0 :
    ((squareFirstNearHeads74.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads74.drop 0).take 1 = [(177917354031751407391, 342821937246779184127, 1197513616878056488663)])
    nearEightLargeFirstNearBlock74Head0Split

theorem nearEightLargeFirstNearBlock74Tail :
    (squareFirstNearHeads74.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock74 :
    squareFirstNearHeads74.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock74Head0
    (nearEightLargeFirstNearBlock74Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
