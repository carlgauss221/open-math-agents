import Erdos1052Z11NearEightLargeFirstFartherCheck061Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck060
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

theorem nearEightLargeFirstFartherBlock93Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 574669824898593973831 ([81018465710462545231,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 574669824898593973831 ([81018465710462545231,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 574669824898593973831 ([81018465710462545231,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 574669824898593973831 ([81018465710462545231,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 574669824898593973831 ([81018465710462545231,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 222800780807521697791 574669824898593973831 ([81018465710462545231,222800780807521697791,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 222800780807521697791, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock93Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstFartherBlock93Head3SplitS1
    (nearEightLargeFirstFartherBlock93Head3SplitTail))

theorem nearEightLargeFirstFartherBlock93Head3 :
    ((squareFirstFartherHeads93.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads93.drop 3).take 1 = [(81018465710462545231, 222800780807521697791, 574669824898593973831)])
    nearEightLargeFirstFartherBlock93Head3Split

theorem nearEightLargeFirstFartherBlock93Head4 :
    ((squareFirstFartherHeads93.drop 4).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Head5 :
    ((squareFirstFartherHeads93.drop 6).take 4).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93Tail :
    (squareFirstFartherHeads93.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock93 :
    squareFirstFartherHeads93.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock93Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock93Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock93Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock93Head3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock93Head4
    (all_of_parent_slice (i := 6) (k := 4) nearEightLargeFirstFartherBlock93Head5
    (nearEightLargeFirstFartherBlock93Tail))))))

theorem nearEightLargeFirstFartherBlock94Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseFirstFarther) 383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
