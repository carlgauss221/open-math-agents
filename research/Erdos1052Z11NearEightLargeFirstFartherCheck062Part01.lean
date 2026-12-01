import Erdos1052Z11NearEightLargeFirstFartherCheck062Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck061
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

theorem nearEightLargeFirstFartherBlock94Head2SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 ([81018465710462545231,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 ([81018465710462545231,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head2SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 ([81018465710462545231,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 1).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 ([81018465710462545231,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head2SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 ([81018465710462545231,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 487300670404803166207 ([81018465710462545231,314422407899058274303,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 314422407899058274303, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock94Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 6) nearEightLargeFirstFartherBlock94Head2SplitS1
    (nearEightLargeFirstFartherBlock94Head2SplitTail))

theorem nearEightLargeFirstFartherBlock94Head2 :
    ((squareFirstFartherHeads94.drop 2).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads94.drop 2).take 1 = [(81018465710462545231, 314422407899058274303, 487300670404803166207)])
    nearEightLargeFirstFartherBlock94Head2Split

theorem nearEightLargeFirstFartherBlock94Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 ([81018465710462545231,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 ([81018465710462545231,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 ([81018465710462545231,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 ([81018465710462545231,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 ([81018465710462545231,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 314422407899058274303 498650091216252698623 ([81018465710462545231,314422407899058274303,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 314422407899058274303, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock94Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock94Head3SplitS1
    (nearEightLargeFirstFartherBlock94Head3SplitTail))

theorem nearEightLargeFirstFartherBlock94Head3 :
    ((squareFirstFartherHeads94.drop 3).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads94.drop 3).take 1 = [(81018465710462545231, 314422407899058274303, 498650091216252698623)])
    nearEightLargeFirstFartherBlock94Head3Split

theorem nearEightLargeFirstFartherBlock94Head4 :
    ((squareFirstFartherHeads94.drop 4).take 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Head5 :
    ((squareFirstFartherHeads94.drop 6).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94Tail :
    (squareFirstFartherHeads94.drop 11).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock94 :
    squareFirstFartherHeads94.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock94Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock94Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock94Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock94Head3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeFirstFartherBlock94Head4
    (all_of_parent_slice (i := 6) (k := 5) nearEightLargeFirstFartherBlock94Head5
    (nearEightLargeFirstFartherBlock94Tail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
