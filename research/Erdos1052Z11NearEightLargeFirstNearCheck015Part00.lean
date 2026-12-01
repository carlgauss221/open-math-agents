import Erdos1052Z11NearEightLargeFirstNearCheck014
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

theorem nearEightLargeFirstNearBlock24Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 30168330516741023596543 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 30168330516741023596543) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock24Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeFirstNearBlock24Head0SplitS1SplitT1
    (nearEightLargeFirstNearBlock24Head0SplitS1SplitTail))

theorem nearEightLargeFirstNearBlock24Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1 = [30168330516741023596543])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock24Head0SplitS1Split)

theorem nearEightLargeFirstNearBlock24Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 2).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 39212932150208625594367 (extendProducts ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear) 39212932150208625594367) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstNearBlock24Head0SplitS2SplitT0
    (all_of_parent_slice (i := 2) (k := 9) nearEightLargeFirstNearBlock24Head0SplitS2SplitT1
    (nearEightLargeFirstNearBlock24Head0SplitS2SplitTail))

theorem nearEightLargeFirstNearBlock24Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1 = [39212932150208625594367])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock24Head0SplitS2Split)

theorem nearEightLargeFirstNearBlock24Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 18505519322966204489971 ([117845041088275939327,1197513616878056488663,18505519322966204489971].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1197513616878056488663, 18505519322966204489971) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock24Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock24Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock24Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock24Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock24Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeFirstNearBlock24Head0SplitS5
    (nearEightLargeFirstNearBlock24Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock24Head0 :
    ((squareFirstNearHeads24.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads24.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 18505519322966204489971)])
    nearEightLargeFirstNearBlock24Head0Split

theorem nearEightLargeFirstNearBlock24Tail :
    (squareFirstNearHeads24.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock24 :
    squareFirstNearHeads24.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock24Head0
    (nearEightLargeFirstNearBlock24Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
