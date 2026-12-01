import Erdos1052Z11NearEightLargeSecondFartherCheck025Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck024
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

theorem nearEightLargeSecondFartherBlock38Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [2721148123422585257983])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock38Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock38Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 3).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 3011361496229313396223 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 3011361496229313396223) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock38Head0SplitS1SplitT0
    (all_of_parent_slice (i := 3) (k := 7) nearEightLargeSecondFartherBlock38Head0SplitS1SplitT1
    (nearEightLargeSecondFartherBlock38Head0SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock38Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [3011361496229313396223])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock38Head0SplitS1Split)

theorem nearEightLargeSecondFartherBlock38Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock38Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock38Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock38Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock38Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondFartherBlock38Head0SplitS4
    (nearEightLargeSecondFartherBlock38Head0SplitTail)))))

theorem nearEightLargeSecondFartherBlock38Head0 :
    ((squareSecondFartherHeads38.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads38.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 342821937246779184127)])
    nearEightLargeSecondFartherBlock38Head0Split


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
