import Erdos1052Z11NearEightLargeFirstFartherCheck048Part01
import Erdos1052Z11NearEightLargeFirstFartherCheck047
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

theorem nearEightLargeFirstFartherBlock76Head0SplitS6SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock76Head0SplitS6Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1684930904856882839551 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther) 1684930904856882839551) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeFirstFartherBlock76Head0SplitS6SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeFirstFartherBlock76Head0SplitS6SplitT1
    (nearEightLargeFirstFartherBlock76Head0SplitS6SplitTail))

theorem nearEightLargeFirstFartherBlock76Head0SplitS6 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 6).take 1 = [1684930904856882839551])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock76Head0SplitS6Split)

theorem nearEightLargeFirstFartherBlock76Head0SplitS7 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock76Head0SplitS8 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 8).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock76Head0SplitS9 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 10).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock76Head0SplitTail :
    ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock76Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther (81018465710462545231, 117845041088275939327, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeFirstFartherBlock76Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeFirstFartherBlock76Head0SplitS8
    (all_of_parent_slice (i := 10) (k := 4) nearEightLargeFirstFartherBlock76Head0SplitS9
    (nearEightLargeFirstFartherBlock76Head0SplitTail))))))))))

theorem nearEightLargeFirstFartherBlock76Head0 :
    ((squareFirstFartherHeads76.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareFirstFartherHeads76.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 487300670404803166207)])
    nearEightLargeFirstFartherBlock76Head0Split

theorem nearEightLargeFirstFartherBlock76Tail :
    (squareFirstFartherHeads76.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock76 :
    squareFirstFartherHeads76.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 nearFifthBaseFirstFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeFirstFartherBlock76Head0
    (nearEightLargeFirstFartherBlock76Tail)

theorem nearEightLargeFirstFartherBlock77Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 3).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111)) = true := by
  decide +kernel

theorem nearEightLargeFirstFartherBlock77Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 921302829984080986111 (extendProducts ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther) 921302829984080986111) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeFirstFartherBlock77Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 6) nearEightLargeFirstFartherBlock77Head0SplitS0SplitT1
    (nearEightLargeFirstFartherBlock77Head0SplitS0SplitTail))

theorem nearEightLargeFirstFartherBlock77Head0SplitS0 :
    (((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523965341613 40509232342592651263 81018465710462545231 117845041088275939327 498650091216252698623 ([81018465710462545231,117845041088275939327,498650091216252698623].foldl extendProducts nearFifthBaseFirstFarther)).drop 0).take 1 = [921302829984080986111])
    (near_eight_large_fourth_of_fifths nearEightLargeFirstFartherBlock77Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
