import Erdos1052Z11NearEightLargeFirstFartherCheck047Part03
import Erdos1052Z11NearEightLargeFirstFartherCheck046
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

theorem nearEightLargeFirstFartherBlock75Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock75Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock75Head0SplitS8
    (all_of_parent_slice (i := 10) (k := 6) nearEightLargeFirstFartherBlock75Head0SplitS9
    (nearEightLargeFirstFartherBlock75Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock75Head0 :
    ((squareFirstFartherHeads75.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads75.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 383634630657928331263)])
    nearEightLargeFirstFartherBlock75Head0Split

theorem nearEightLargeFirstFartherBlock75Tail :
    (squareFirstFartherHeads75.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock75 :
    squareFirstFartherHeads75.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock75Head0
    (nearEightLargeFirstFartherBlock75Tail)

theorem nearEightLargeFirstFartherBlock76Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 842465452428012702013 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 842465452428012702013 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 842465452428012702013)) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearEightLargePrefixTraversal
