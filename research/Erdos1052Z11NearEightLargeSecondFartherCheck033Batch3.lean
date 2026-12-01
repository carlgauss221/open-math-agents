import Erdos1052Z11NearEightLargeSecondFartherCheck033Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck032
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

theorem nearEightLargeSecondFartherBlock51Head2SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock51Head2SplitS5Split)

theorem nearEightLargeSecondFartherBlock51Head2SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock51Head2SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 8).take 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock51Head2SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 314422407899058274303 ([81018465710462545231,222800780807521697791,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock51Head2Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 222800780807521697791, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock51Head2SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock51Head2SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock51Head2SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock51Head2SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock51Head2SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock51Head2SplitS5
    (all_of_parent_slice (i := 6) (k := 2) nearEightLargeSecondFartherBlock51Head2SplitS6
    (all_of_parent_slice (i := 8) (k := 6) nearEightLargeSecondFartherBlock51Head2SplitS7
    (nearEightLargeSecondFartherBlock51Head2SplitTail))))))))

theorem nearEightLargeSecondFartherBlock51Head2 :
    ((squareSecondFartherHeads51.drop 6).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads51.drop 6).take 1 = [(81018465710462545231, 222800780807521697791, 314422407899058274303)])
    nearEightLargeSecondFartherBlock51Head2Split

theorem nearEightLargeSecondFartherBlock51Tail :
    (squareSecondFartherHeads51.drop 7).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock51 :
    squareSecondFartherHeads51.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 2) nearEightLargeSecondFartherBlock51Head0
    (all_of_parent_slice (i := 2) (k := 4) nearEightLargeSecondFartherBlock51Head1
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock51Head2
    (nearEightLargeSecondFartherBlock51Tail)))

theorem nearEightLargeSecondFartherBlock52Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 3).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0SplitS0SplitT2 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 7).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 14).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 383634630657928331263 (extendProducts ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
