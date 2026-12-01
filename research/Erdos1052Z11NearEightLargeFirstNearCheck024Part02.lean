import Erdos1052Z11NearEightLargeFirstNearCheck024Part00
import Erdos1052Z11NearEightLargeFirstNearCheck024Part01
import Erdos1052Z11NearEightLargeFirstNearCheck023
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

theorem nearEightLargeFirstNearBlock40Head0SplitS2 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head0SplitS3 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 3).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355525965987071 ([117845041088275939327,1545350439897193424527,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1545350439897193424527, 9803234355525965987071) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock40Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock40Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock40Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 3) nearEightLargeFirstNearBlock40Head0SplitS3
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstNearBlock40Head0SplitS4
    (nearEightLargeFirstNearBlock40Head0SplitTail)))))

theorem nearEightLargeFirstNearBlock40Head0 :
    ((squareFirstNearHeads40.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads40.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 9803234355525965987071)])
    nearEightLargeFirstNearBlock40Head0Split

theorem nearEightLargeFirstNearBlock40Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock40Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 10884592478940280645777 (extendProducts ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10884592478940280645777) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstNearBlock40Head1SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstNearBlock40Head1SplitS0SplitT1
    (nearEightLargeFirstNearBlock40Head1SplitS0SplitTail))

theorem nearEightLargeFirstNearBlock40Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 9803234355530954362111 ([117845041088275939327,1545350439897193424527,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [10884592478940280645777])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock40Head1SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
