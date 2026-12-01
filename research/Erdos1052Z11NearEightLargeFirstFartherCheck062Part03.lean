import Erdos1052Z11NearEightLargeFirstFartherCheck062Part02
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

theorem nearEightLargeFirstFartherBlock95Head2 :
    ((squareFirstFartherHeads95.drop 2).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Head3SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 487300670404803166207 ([81018465710462545231,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 487300670404803166207 ([81018465710462545231,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Head3SplitS1 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 487300670404803166207 ([81018465710462545231,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 487300670404803166207 ([81018465710462545231,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Head3SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 487300670404803166207 ([81018465710462545231,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 383634630657928331263 487300670404803166207 ([81018465710462545231,383634630657928331263,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 383634630657928331263, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeFirstFartherBlock95Head3SplitS0
    (all_of_parent_slice (i := 2) (k := 5) nearEightLargeFirstFartherBlock95Head3SplitS1
    (nearEightLargeFirstFartherBlock95Head3SplitTail))

theorem nearEightLargeFirstFartherBlock95Head3 :
    ((squareFirstFartherHeads95.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads95.drop 9).take 1 = [(81018465710462545231, 383634630657928331263, 487300670404803166207)])
    nearEightLargeFirstFartherBlock95Head3Split

theorem nearEightLargeFirstFartherBlock95Head4 :
    ((squareFirstFartherHeads95.drop 10).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Head5 :
    ((squareFirstFartherHeads95.drop 11).take 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Head6 :
    ((squareFirstFartherHeads95.drop 19).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95Tail :
    (squareFirstFartherHeads95.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock95 :
    squareFirstFartherHeads95.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock95Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock95Head1
    (all_of_parent_slice (i := 2) (k := 7) nearEightLargeFirstFartherBlock95Head2
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeFirstFartherBlock95Head3
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeFirstFartherBlock95Head4
    (all_of_parent_slice (i := 11) (k := 8) nearEightLargeFirstFartherBlock95Head5
    (all_of_parent_slice (i := 19) (k := 5) nearEightLargeFirstFartherBlock95Head6
    (nearEightLargeFirstFartherBlock95Tail)))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
