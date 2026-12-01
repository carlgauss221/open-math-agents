import Erdos1052Z11NearEightLargeFirstFartherCheck046Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck045
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareFirstFartherHeads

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

theorem nearEightLargeFirstFartherBlock73Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock73Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock73Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock73Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock73Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock73Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeFirstFartherBlock73Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 4) nearEightLargeFirstFartherBlock73Head0SplitS8
    (nearEightLargeFirstFartherBlock73Head0SplitTail)))))))))

theorem nearEightLargeFirstFartherBlock73Head0 :
    ((squareFirstFartherHeads73.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads73.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 314422407899058274303)])
    nearEightLargeFirstFartherBlock73Head0Split

theorem nearEightLargeFirstFartherBlock73Tail :
    (squareFirstFartherHeads73.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock73 :
    squareFirstFartherHeads73.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock73Head0
    (nearEightLargeFirstFartherBlock73Tail)

theorem nearEightLargeFirstFartherBlock74Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock74Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2450808588881491496767 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 2450808588881491496767) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock74Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock74Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock74Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock74Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [2450808588881491496767])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock74Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
