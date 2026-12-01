import Erdos1052Z11NearEightLargeSecondFartherCheck024Batch1
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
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

theorem nearEightLargeSecondFartherBlock36Head5 :
    ((squareSecondFartherHeads36.drop 5).take 5).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36Tail :
    (squareSecondFartherHeads36.drop 10).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock36 :
    squareSecondFartherHeads36.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock36Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock36Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock36Head2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock36Head3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock36Head4
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock36Head5
    (nearEightLargeSecondFartherBlock36Tail))))))

theorem nearEightLargeSecondFartherBlock37Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)).drop 4).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 8439961874473915773151 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 8439961874473915773151) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock37Head0SplitS1SplitT0
    (all_of_parent_slice (i := 4) (k := 6) nearEightLargeSecondFartherBlock37Head0SplitS1SplitT1
    (nearEightLargeSecondFartherBlock37Head0SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock37Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [8439961874473915773151])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock37Head0SplitS1Split)

theorem nearEightLargeSecondFartherBlock37Head0SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 9803234355530954362111 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 9803234355530954362111 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 9803234355530954362111 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)).drop 3).take 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 9803234355530954362111 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock37Head0SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 9803234355530954362111 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 117845041088275939327 314422407899058274303 9803234355530954362111 (extendProducts ([81018465710462545231,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 9803234355530954362111)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
