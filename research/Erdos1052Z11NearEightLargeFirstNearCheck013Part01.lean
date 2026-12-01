import Erdos1052Z11NearEightLargeFirstNearCheck013Part00
import Erdos1052Z11NearEightLargeFirstNearCheck012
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

theorem nearEightLargeFirstNearBlock19Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 8).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock19Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 9803234355530954362111 ([117845041088275939327,1197513616878056488663,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock19Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1197513616878056488663, 9803234355530954362111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstNearBlock19Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 7) nearEightLargeFirstNearBlock19Head0SplitS8
    (nearEightLargeFirstNearBlock19Head0SplitTail)))))))))

theorem nearEightLargeFirstNearBlock19Head0 :
    ((squareFirstNearHeads19.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads19.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 9803234355530954362111)])
    nearEightLargeFirstNearBlock19Head0Split

theorem nearEightLargeFirstNearBlock19Tail :
    (squareFirstNearHeads19.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock19 :
    squareFirstNearHeads19.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock19Head0
    (nearEightLargeFirstNearBlock19Tail)

theorem nearEightLargeFirstNearBlock20Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock20Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock20Head0SplitS0SplitT1
    (nearEightLargeFirstNearBlock20Head0SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock20Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [96363567882850084585471])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock20Head0SplitS0Split)

theorem nearEightLargeFirstNearBlock20Head0SplitS1 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
