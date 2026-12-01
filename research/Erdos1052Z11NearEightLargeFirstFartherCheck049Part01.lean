import Erdos1052Z11NearEightLargeFirstFartherCheck049Part00
import Erdos1052Z11NearEightLargeFirstFartherCheck048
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

theorem nearEightLargeFirstFartherBlock77Head0SplitS6SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS6SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527)).drop 5).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock77Head0SplitS6SplitT0
    (all_of_parent_slice (i := 5) (k := 4) nearEightLargeFirstFartherBlock77Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock77Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock77Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock77Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock77Head0SplitS7SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS7SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS7SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS7Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeFirstFartherBlock77Head0SplitS7SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeFirstFartherBlock77Head0SplitS7SplitT1
    (nearEightLargeFirstFartherBlock77Head0SplitS7SplitTail))

theorem nearEightLargeFirstFartherBlock77Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock77Head0SplitS7Split)

theorem nearEightLargeFirstFartherBlock77Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 9).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 498650091216252698623) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeFirstFartherBlock77Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeFirstFartherBlock77Head0SplitS9
    (nearEightLargeFirstFartherBlock77Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock77Head0 :
    ((squareFirstFartherHeads77.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads77.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 498650091216252698623)])
    nearEightLargeFirstFartherBlock77Head0Split

theorem nearEightLargeFirstFartherBlock77Tail :
    (squareFirstFartherHeads77.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77 :
    squareFirstFartherHeads77.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock77Head0
    (nearEightLargeFirstFartherBlock77Tail)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
