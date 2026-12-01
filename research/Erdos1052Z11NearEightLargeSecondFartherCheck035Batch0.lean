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

theorem nearEightLargeSecondFartherBlock53Tail :
    (squareSecondFartherHeads53.drop 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53 :
    squareSecondFartherHeads53.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock53Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock53Head1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock53Head2
    (nearEightLargeSecondFartherBlock53Tail)))

theorem nearEightLargeSecondFartherBlock54Head0 :
    ((squareSecondFartherHeads54.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head1 :
    ((squareSecondFartherHeads54.drop 1).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head2 :
    ((squareSecondFartherHeads54.drop 4).take 3).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 5).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock54Head3SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 6) nearEightLargeSecondFartherBlock54Head3SplitS0SplitT1
    (nearEightLargeSecondFartherBlock54Head3SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock54Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock54Head3SplitS0Split)

theorem nearEightLargeSecondFartherBlock54Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 314422407899058274303 342821937246779184127 ([81018465710462545231,314422407899058274303,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
