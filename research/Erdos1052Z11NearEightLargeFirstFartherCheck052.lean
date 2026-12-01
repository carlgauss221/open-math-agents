import Erdos1052Z11NearEightLargeFirstFartherCheck052Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck051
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

theorem nearEightLargeFirstFartherBlock82Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head2SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1197513616878056488663 ([81018465710462545231,117845041088275939327,1197513616878056488663].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 1197513616878056488663) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock82Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeFirstFartherBlock82Head2SplitS1
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock82Head2SplitS2
    (nearEightLargeFirstFartherBlock82Head2SplitTail)))

theorem nearEightLargeFirstFartherBlock82Head2 :
    ((squareFirstFartherHeads82.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads82.drop 2).take 1 = [(81018465710462545231, 117845041088275939327, 1197513616878056488663)])
    nearEightLargeFirstFartherBlock82Head2Split

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
