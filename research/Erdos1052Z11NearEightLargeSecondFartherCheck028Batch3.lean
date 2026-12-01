import Erdos1052Z11NearEightLargeSecondFartherCheck028Batch2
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

theorem nearEightLargeSecondFartherBlock44Head0 :
    ((squareSecondFartherHeads44.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads44.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 891203123142730227457)])
    nearEightLargeSecondFartherBlock44Head0Split

theorem nearEightLargeSecondFartherBlock44Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 5).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 935394667426513682431 (extendProducts ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther) 935394667426513682431) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock44Head1SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock44Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock44Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock44Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [935394667426513682431])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock44Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock44Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 921302829984080986111 ([81018465710462545231,117845041088275939327,921302829984080986111].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock44Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 921302829984080986111) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock44Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock44Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock44Head1SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock44Head1SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock44Head1SplitS4
    (nearEightLargeSecondFartherBlock44Head1SplitTail)))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
