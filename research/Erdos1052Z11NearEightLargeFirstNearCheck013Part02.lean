import Erdos1052Z11NearEightLargeFirstNearCheck013Part00
import Erdos1052Z11NearEightLargeFirstNearCheck013Part01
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

theorem nearEightLargeFirstNearBlock20Head0SplitS3SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS3SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 148273919618275713844207 (extendProducts ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear) 148273919618275713844207) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstNearBlock20Head0SplitS3SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock20Head0SplitS3SplitT1
    (nearEightLargeFirstNearBlock20Head0SplitS3SplitTail))

theorem nearEightLargeFirstNearBlock20Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 1 = [148273919618275713844207])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock20Head0SplitS3Split)

theorem nearEightLargeFirstNearBlock20Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10884592478940280645777 ([117845041088275939327,1197513616878056488663,10884592478940280645777].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1197513616878056488663, 10884592478940280645777) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock20Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock20Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock20Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock20Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock20Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 7) nearEightLargeFirstNearBlock20Head0SplitS5
    (nearEightLargeFirstNearBlock20Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock20Head0 :
    ((squareFirstNearHeads20.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads20.drop 0).take 1 = [(117845041088275939327, 1197513616878056488663, 10884592478940280645777)])
    nearEightLargeFirstNearBlock20Head0Split

theorem nearEightLargeFirstNearBlock20Tail :
    (squareFirstNearHeads20.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock20 :
    squareFirstNearHeads20.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock20Head0
    (nearEightLargeFirstNearBlock20Tail)

theorem nearEightLargeFirstNearBlock21Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1197513616878056488663 10953302443211727306751 96363567882850084585471 (extendProducts ([117845041088275939327,1197513616878056488663,10953302443211727306751].foldl extendProducts nearFifthBaseFirstNear) 96363567882850084585471)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
