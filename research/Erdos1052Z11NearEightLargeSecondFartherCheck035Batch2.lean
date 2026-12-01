import Erdos1052Z11NearEightLargeSecondFartherCheck035Batch1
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

theorem nearEightLargeSecondFartherBlock54Head6 :
    ((squareSecondFartherHeads54.drop 10).take 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head7SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head7SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 4).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head7SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head7SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 342821937246779184127 383634630657928331263 ([81018465710462545231,342821937246779184127,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Head7Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 342821937246779184127, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock54Head7SplitS0
    (all_of_parent_slice (i := 1) (k := 4) nearEightLargeSecondFartherBlock54Head7SplitS1
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock54Head7SplitS2
    (nearEightLargeSecondFartherBlock54Head7SplitTail)))

theorem nearEightLargeSecondFartherBlock54Head7 :
    ((squareSecondFartherHeads54.drop 17).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads54.drop 17).take 1 = [(81018465710462545231, 342821937246779184127, 383634630657928331263)])
    nearEightLargeSecondFartherBlock54Head7Split

theorem nearEightLargeSecondFartherBlock54Head8 :
    ((squareSecondFartherHeads54.drop 18).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54Tail :
    (squareSecondFartherHeads54.drop 24).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock54 :
    squareSecondFartherHeads54.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock54Head0
    (all_of_parent_slice (i := 1) (k := 3) nearEightLargeSecondFartherBlock54Head1
    (all_of_parent_slice (i := 4) (k := 3) nearEightLargeSecondFartherBlock54Head2
    (all_of_parent_slice (i := 7) (k := 1) nearEightLargeSecondFartherBlock54Head3
    (all_of_parent_slice (i := 8) (k := 1) nearEightLargeSecondFartherBlock54Head4
    (all_of_parent_slice (i := 9) (k := 1) nearEightLargeSecondFartherBlock54Head5
    (all_of_parent_slice (i := 10) (k := 7) nearEightLargeSecondFartherBlock54Head6
    (all_of_parent_slice (i := 17) (k := 1) nearEightLargeSecondFartherBlock54Head7
    (all_of_parent_slice (i := 18) (k := 6) nearEightLargeSecondFartherBlock54Head8
    (nearEightLargeSecondFartherBlock54Tail)))))))))

theorem nearEightLargeSecondFartherBlock55Head0 :
    ((squareSecondFartherHeads55.drop 0).take 9).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock55Head1 :
    ((squareSecondFartherHeads55.drop 9).take 8).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
