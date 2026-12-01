import Erdos1052Z11NearEightLargeFirstNearCheck023Part00
import Erdos1052Z11NearEightLargeFirstNearCheck023Part01
import Erdos1052Z11NearEightLargeFirstNearCheck022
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

theorem nearEightLargeFirstNearBlock38Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 10953302443211727306751 (extendProducts ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstNearBlock38Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstNearBlock38Head0SplitS4SplitT1
    (nearEightLargeFirstNearBlock38Head0SplitS4SplitTail))

theorem nearEightLargeFirstNearBlock38Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 4).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock38Head0SplitS4Split)

theorem nearEightLargeFirstNearBlock38Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 7).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 6586324892829310687651 ([117845041088275939327,1545350439897193424527,6586324892829310687651].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1545350439897193424527, 6586324892829310687651) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstNearBlock38Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 6) nearEightLargeFirstNearBlock38Head0SplitS7
    (nearEightLargeFirstNearBlock38Head0SplitTail))))))))

theorem nearEightLargeFirstNearBlock38Head0 :
    ((squareFirstNearHeads38.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads38.drop 0).take 1 = [(117845041088275939327, 1545350439897193424527, 6586324892829310687651)])
    nearEightLargeFirstNearBlock38Head0Split

theorem nearEightLargeFirstNearBlock38Tail :
    (squareFirstNearHeads38.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock38 :
    squareFirstNearHeads38.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock38Head0
    (nearEightLargeFirstNearBlock38Tail)

theorem nearEightLargeFirstNearBlock39Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355525965987071 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1545350439897193424527 8439961874473915773151 9803234355525965987071 (extendProducts ([117845041088275939327,1545350439897193424527,8439961874473915773151].foldl extendProducts nearFifthBaseFirstNear) 9803234355525965987071)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
