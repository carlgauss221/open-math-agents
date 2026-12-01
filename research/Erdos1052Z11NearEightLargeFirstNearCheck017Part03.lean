import Erdos1052Z11NearEightLargeFirstNearCheck017Part00
import Erdos1052Z11NearEightLargeFirstNearCheck017Part01
import Erdos1052Z11NearEightLargeFirstNearCheck017Part02
import Erdos1052Z11NearEightLargeFirstNearCheck016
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

theorem nearEightLargeFirstNearBlock28Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355525965987071 ([117845041088275939327,1371287748987116736511,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 5).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355525965987071 ([117845041088275939327,1371287748987116736511,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock28Head0SplitTail :
    ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355525965987071 ([117845041088275939327,1371287748987116736511,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355525965987071 ([117845041088275939327,1371287748987116736511,9803234355525965987071].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock28Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear (117845041088275939327, 1371287748987116736511, 9803234355525965987071) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock28Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstNearBlock28Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstNearBlock28Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstNearBlock28Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstNearBlock28Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeFirstNearBlock28Head0SplitS5
    (nearEightLargeFirstNearBlock28Head0SplitTail))))))

theorem nearEightLargeFirstNearBlock28Head0 :
    ((squareFirstNearHeads28.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstNearHeads28.drop 0).take 1 = [(117845041088275939327, 1371287748987116736511, 9803234355525965987071)])
    nearEightLargeFirstNearBlock28Head0Split

theorem nearEightLargeFirstNearBlock28Tail :
    (squareFirstNearHeads28.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock28 :
    squareFirstNearHeads28.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 nearFifthBaseFirstNear) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock28Head0
    (nearEightLargeFirstNearBlock28Tail)

theorem nearEightLargeFirstNearBlock29Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 0).take 1).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 1).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 3).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS0SplitT3 :
    (((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 5).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751)) = true := by
  decide +kernel

theorem nearEightLargeFirstNearBlock29Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 10953302443211727306751 (extendProducts ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear) 10953302443211727306751) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstNearBlock29Head0SplitS0SplitT0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstNearBlock29Head0SplitS0SplitT1
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeFirstNearBlock29Head0SplitS0SplitT2
    (all_of_parent_slice (i := 5) (k := 9) nearEightLargeFirstNearBlock29Head0SplitS0SplitT3
    (nearEightLargeFirstNearBlock29Head0SplitS0SplitTail))))

theorem nearEightLargeFirstNearBlock29Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 25364273089539473407 117845041088275939327 1371287748987116736511 9803234355530954362111 ([117845041088275939327,1371287748987116736511,9803234355530954362111].foldl extendProducts nearFifthBaseFirstNear)).drop 0).take 1 = [10953302443211727306751])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstNearBlock29Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
