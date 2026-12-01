import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck030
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

theorem nearEightLargeSecondFartherBlock47Head0SplitS9 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock47Head0SplitS10 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 12).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock47Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 15).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 314422407899058274303 ([81018465710462545231,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock47Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 177917354031751407391, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS7
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock47Head0SplitS8
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondFartherBlock47Head0SplitS9
    (all_of_parent_slice (i := 12) (k := 3) nearEightLargeSecondFartherBlock47Head0SplitS10
    (nearEightLargeSecondFartherBlock47Head0SplitTail)))))))))))

theorem nearEightLargeSecondFartherBlock47Head0 :
    ((squareSecondFartherHeads47.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads47.drop 0).take 1 = [(81018465710462545231, 177917354031751407391, 314422407899058274303)])
    nearEightLargeSecondFartherBlock47Head0Split

theorem nearEightLargeSecondFartherBlock47Tail :
    (squareSecondFartherHeads47.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock47 :
    squareSecondFartherHeads47.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock47Head0
    (nearEightLargeSecondFartherBlock47Tail)

theorem nearEightLargeSecondFartherBlock48Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 3).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 8).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock48Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 177917354031751407391 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 3) nearEightLargeSecondFartherBlock48Head0SplitS0SplitT0
    (all_of_parent_slice (i := 3) (k := 5) nearEightLargeSecondFartherBlock48Head0SplitS0SplitT1
    (all_of_parent_slice (i := 8) (k := 4) nearEightLargeSecondFartherBlock48Head0SplitS0SplitT2
    (nearEightLargeSecondFartherBlock48Head0SplitS0SplitTail)))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
