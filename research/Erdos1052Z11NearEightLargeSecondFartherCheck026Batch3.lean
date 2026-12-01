import Erdos1052Z11NearEightLargeSecondFartherCheck026Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck025
import Erdos1052Z11NearFifthDenominatorBaseProducts
import Erdos1052Z11NearSquareSecondFartherHeads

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

theorem nearEightLargeSecondFartherBlock40Head0SplitS5SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0SplitS5SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)).drop 7).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0SplitS5SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0SplitS5Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 1545350439897193424527 (extendProducts ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther) 1545350439897193424527) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock40Head0SplitS5SplitT0
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondFartherBlock40Head0SplitS5SplitT1
    (nearEightLargeSecondFartherBlock40Head0SplitS5SplitTail))

theorem nearEightLargeSecondFartherBlock40Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1 = [1545350439897193424527])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock40Head0SplitS5Split)

theorem nearEightLargeSecondFartherBlock40Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 487300670404803166207 ([81018465710462545231,117845041088275939327,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock40Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 487300670404803166207) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock40Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 5) nearEightLargeSecondFartherBlock40Head0SplitS8
    (nearEightLargeSecondFartherBlock40Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock40Head0 :
    ((squareSecondFartherHeads40.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads40.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 487300670404803166207)])
    nearEightLargeSecondFartherBlock40Head0Split

theorem nearEightLargeSecondFartherBlock40Tail :
    (squareSecondFartherHeads40.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
