import Erdos1052Z11NearEightLargeFirstFartherCheck052Part00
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

theorem nearEightLargeFirstFartherBlock81Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 942757631008264484863 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock81Head1SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock81Head1SplitS1SplitT1
    (nearEightLargeFirstFartherBlock81Head1SplitS1SplitTail))

theorem nearEightLargeFirstFartherBlock81Head1SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock81Head1SplitS1Split)

theorem nearEightLargeFirstFartherBlock81Head1SplitS2 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1SplitS3 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock81Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock81Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock81Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock81Head1SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock81Head1SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock81Head1SplitS5
    (nearEightLargeFirstFartherBlock81Head1SplitTail))))))

theorem nearEightLargeFirstFartherBlock81Head1 :
    ((squareFirstFartherHeads81.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads81.drop 1).take 1 = [(81018465710462545231, 117845041088275939327, 921302829984080986111)])
    nearEightLargeFirstFartherBlock81Head1Split

theorem nearEightLargeFirstFartherBlock81Tail :
    (squareFirstFartherHeads81.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock81 :
    squareFirstFartherHeads81.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock81Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock81Head1
    (nearEightLargeFirstFartherBlock81Tail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
