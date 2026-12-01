import Erdos1052Z11NearEightLargeSecondFartherCheck035Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck034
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

theorem nearEightLargeSecondFartherBlock54Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 314422407899058274303, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock54Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock54Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock54Head3SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock54Head3SplitS3
    (nearEightLargeSecondFartherBlock54Head3SplitTail))))

theorem nearEightLargeSecondFartherBlock54Head3 :
    ((squareSecondFartherHeads54.drop 7).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads54.drop 7).take 1 = [(81018465710462545231, 314422407899058274303, 342821937246779184127)])
    nearEightLargeSecondFartherBlock54Head3Split

theorem nearEightLargeSecondFartherBlock54Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head4SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head4SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head4SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 383634630657928331263 ([81018465710462545231,314422407899058274303,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head4Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 314422407899058274303, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock54Head4SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock54Head4SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock54Head4SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock54Head4SplitS3
    (nearEightLargeSecondFartherBlock54Head4SplitTail))))

theorem nearEightLargeSecondFartherBlock54Head4 :
    ((squareSecondFartherHeads54.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads54.drop 8).take 1 = [(81018465710462545231, 314422407899058274303, 383634630657928331263)])
    nearEightLargeSecondFartherBlock54Head4Split

theorem nearEightLargeSecondFartherBlock54Head5 :
    ((squareSecondFartherHeads54.drop 9).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
