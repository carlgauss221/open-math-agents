import Erdos1052Z11NearEightLargeFirstFartherCheck044Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck043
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

theorem nearEightLargeFirstFartherBlock71Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 921302829984080986111 ([81018465710462545231,111400390403704158943,921302829984080986111].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 111400390403704158943, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock71Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock71Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock71Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock71Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock71Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock71Head0SplitS5
    (nearEightLargeFirstFartherBlock71Head0SplitTail))))))

theorem nearEightLargeFirstFartherBlock71Head0 :
    ((squareFirstFartherHeads71.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads71.drop 0).take 1 = [(81018465710462545231, 111400390403704158943, 921302829984080986111)])
    nearEightLargeFirstFartherBlock71Head0Split

theorem nearEightLargeFirstFartherBlock71Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock71Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 942757631008264484863 (extendProducts ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther) 942757631008264484863) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeFirstFartherBlock71Head1SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeFirstFartherBlock71Head1SplitS0SplitT1
    (nearEightLargeFirstFartherBlock71Head1SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock71Head1SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 111400390403704158943 935394667426513682431 ([81018465710462545231,111400390403704158943,935394667426513682431].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [942757631008264484863])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock71Head1SplitS0Split)

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
