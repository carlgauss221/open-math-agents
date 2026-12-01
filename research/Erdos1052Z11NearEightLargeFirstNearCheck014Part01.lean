import Erdos1052Z11NearEightLargeFirstNearCheck014Part00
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

theorem nearEightLargeFirstNearBlock22Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock22Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock22Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock22Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock22Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock22Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock22Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 45546842632128360292351 (extendProducts ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear) 45546842632128360292351) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock22Head0SplitS2SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstNearBlock22Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock22Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock22Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [45546842632128360292351])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock22Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock22Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 13479447061990845223993 ([117845041088275939327,1197513616878056488663,13479447061990845223993].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1197513616878056488663, 13479447061990845223993) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock22Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock22Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock22Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock22Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstNearBlock22Head0SplitS4
    (nearEightLargeFirstNearBlock22Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock22Head0 :
    ((squareFirstNearHeads22.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads22.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 13479447061990845223993)])
    nearEightLargeFirstNearBlock22Head0Split

theorem nearEightLargeFirstNearBlock22Tail :
    (squareFirstNearHeads22.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock22 :
    squareFirstNearHeads22.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock22Head0
    (nearEightLargeFirstNearBlock22Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
