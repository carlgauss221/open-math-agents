import Erdos1052Z11NearEightLargeSecondFartherCheck028Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck027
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

theorem nearEightLargeSecondFartherBlock43Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 648147725985517666303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock43Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 2) nearEightLargeSecondFartherBlock43Head0SplitS7
    (all_of_parent_slice (i := 9) (k := 5) nearEightLargeSecondFartherBlock43Head0SplitS8
    (nearEightLargeSecondFartherBlock43Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock43Head0 :
    ((squareSecondFartherHeads43.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads43.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 648147725985517666303)])
    nearEightLargeSecondFartherBlock43Head0Split

theorem nearEightLargeSecondFartherBlock43Tail :
    (squareSecondFartherHeads43.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock43 :
    squareSecondFartherHeads43.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock43Head0
    (nearEightLargeSecondFartherBlock43Tail)

theorem nearEightLargeSecondFartherBlock44Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 891203123142730227457 ([81018465710462545231,117845041088275939327,891203123142730227457].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 891203123142730227457) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock44Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock44Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock44Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock44Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock44Head0SplitS4
    (all_of_parent_slice (i := 10) (k := 1) nearEightLargeSecondFartherBlock44Head0SplitS5
    (nearEightLargeSecondFartherBlock44Head0SplitTail))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
