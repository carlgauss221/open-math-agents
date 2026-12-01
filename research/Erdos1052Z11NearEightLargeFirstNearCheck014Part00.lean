import Erdos1052Z11NearEightLargeFirstNearCheck013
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

theorem nearEightLargeFirstNearBlock21Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock21Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock21Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock21Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock21Head0SplitS4SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock21Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock21Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock21Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [148273919618275713844207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock21Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock21Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock21Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock21Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1197513616878056488663, 10953302443211727306751) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock21Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock21Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock21Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock21Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock21Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock21Head0SplitS5
    (nearEightLargeFirstNearBlock21Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock21Head0 :
    ((squareFirstNearHeads21.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads21.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 10953302443211727306751)])
    nearEightLargeFirstNearBlock21Head0Split

theorem nearEightLargeFirstNearBlock21Tail :
    (squareFirstNearHeads21.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock21 :
    squareFirstNearHeads21.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock21Head0
    (nearEightLargeFirstNearBlock21Tail)

theorem nearEightLargeFirstNearBlock22Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 7).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock22Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 4) nearEightLargeFirstNearBlock22Head0SplitS0SplitT1
    (all_of_parent_slice (i := 7) (k := 5) nearEightLargeFirstNearBlock22Head0SplitS0SplitT2
    (nearEightLargeFirstNearBlock22Head0SplitS0SplitTail)))

theorem nearEightLargeFirstNearBlock22Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock22Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
