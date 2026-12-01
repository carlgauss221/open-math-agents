import Erdos1052Z11NearEightLargeFirstFartherCheck050Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck049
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

theorem nearEightLargeFirstFartherBlock79Head0SplitS4 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0SplitS5 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 1149339649797187947661 (extendProducts ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther) 1149339649797187947661) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock79Head0SplitS7SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock79Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock79Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock79Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 12).take 1 = [1149339649797187947661])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock79Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock79Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 574669824898593973831 ([81018465710462545231,117845041088275939327,574669824898593973831].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 574669824898593973831) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock79Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 2) nearEightLargeFirstFartherBlock79Head0SplitS1
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock79Head0SplitS2
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock79Head0SplitS3
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock79Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeFirstFartherBlock79Head0SplitS5
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeFirstFartherBlock79Head0SplitS6
    (all_of_parent_slice (i := 12) (k := 1) nearEightLargeFirstFartherBlock79Head0SplitS7
    (nearEightLargeFirstFartherBlock79Head0SplitTail))))))))

theorem nearEightLargeFirstFartherBlock79Head0 :
    ((squareFirstFartherHeads79.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads79.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 574669824898593973831)])
    nearEightLargeFirstFartherBlock79Head0Split

theorem nearEightLargeFirstFartherBlock79Tail :
    (squareFirstFartherHeads79.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock79 :
    squareFirstFartherHeads79.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock79Head0
    (nearEightLargeFirstFartherBlock79Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
