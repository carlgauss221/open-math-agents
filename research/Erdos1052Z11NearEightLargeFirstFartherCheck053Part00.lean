import Erdos1052Z11NearEightLargeFirstFartherCheck052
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

theorem nearEightLargeFirstFartherBlock82Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1371287748987116736511 ([81018465710462545231,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1371287748987116736511 ([81018465710462545231,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1371287748987116736511 ([81018465710462545231,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 3).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1371287748987116736511 ([81018465710462545231,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1371287748987116736511 ([81018465710462545231,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 1371287748987116736511 ([81018465710462545231,117845041088275939327,1371287748987116736511].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 1371287748987116736511) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock82Head3SplitS0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeFirstFartherBlock82Head3SplitS1
    (nearEightLargeFirstFartherBlock82Head3SplitTail))

theorem nearEightLargeFirstFartherBlock82Head3 :
    ((squareFirstFartherHeads82.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads82.drop 3).take 1 = [(81018465710462545231, 117845041088275939327, 1371287748987116736511)])
    nearEightLargeFirstFartherBlock82Head3Split

theorem nearEightLargeFirstFartherBlock82Head4 :
    ((squareFirstFartherHeads82.drop 4).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Head5 :
    ((squareFirstFartherHeads82.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82Tail :
    (squareFirstFartherHeads82.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock82 :
    squareFirstFartherHeads82.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock82Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock82Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock82Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock82Head3
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeFirstFartherBlock82Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock82Head5
    (nearEightLargeFirstFartherBlock82Tail))))))

theorem nearEightLargeFirstFartherBlock83Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 0).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock83Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)).drop 2).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 177917354031751407391 222800780807521697791 648147725985517666303 (extendProducts ([81018465710462545231,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseFirstFarther) 648147725985517666303)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
