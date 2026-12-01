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

theorem nearEightLargeSecondFartherBlock37Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 117845041088275939327, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock37Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock37Head0SplitS7
    (all_of_parent_slice (i := 10) (k := 3) nearEightLargeSecondFartherBlock37Head0SplitS8
    (nearEightLargeSecondFartherBlock37Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock37Head0 :
    ((squareSecondFartherHeads37.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads37.drop 0).take 1 = [(81018465710462545231, 117845041088275939327, 314422407899058274303)])
    nearEightLargeSecondFartherBlock37Head0Split

theorem nearEightLargeSecondFartherBlock37Tail :
    (squareSecondFartherHeads37.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37 :
    squareSecondFartherHeads37.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock37Head0
    (nearEightLargeSecondFartherBlock37Tail)

theorem nearEightLargeSecondFartherBlock38Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 3).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock38Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 342821937246779184127 2721148123422585257983 (extendProducts ([81018465710462545231,117845041088275939327,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 2721148123422585257983) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock38Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 8) nearEightLargeSecondFartherBlock38Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock38Head0SplitS0SplitTail))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
