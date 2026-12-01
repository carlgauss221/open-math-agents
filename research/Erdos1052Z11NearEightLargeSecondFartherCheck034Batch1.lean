import Erdos1052Z11NearEightLargeSecondFartherCheck034Batch0
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck033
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

theorem nearEightLargeSecondFartherBlock52Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 342821937246779184127 ([81018465710462545231,222800780807521697791,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 222800780807521697791, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock52Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock52Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock52Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock52Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 2) nearEightLargeSecondFartherBlock52Head0SplitS4
    (all_of_parent_slice (i := 6) (k := 7) nearEightLargeSecondFartherBlock52Head0SplitS5
    (nearEightLargeSecondFartherBlock52Head0SplitTail))))))

theorem nearEightLargeSecondFartherBlock52Head0 :
    ((squareSecondFartherHeads52.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads52.drop 0).take 1 = [(81018465710462545231, 222800780807521697791, 342821937246779184127)])
    nearEightLargeSecondFartherBlock52Head0Split

theorem nearEightLargeSecondFartherBlock52Tail :
    (squareSecondFartherHeads52.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock52 :
    squareSecondFartherHeads52.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock52Head0
    (nearEightLargeSecondFartherBlock52Tail)

theorem nearEightLargeSecondFartherBlock53Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 4).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)).drop 12).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 487300670404803166207 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 487300670404803166207) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock53Head0SplitS0SplitT0
    (all_of_parent_slice (i := 4) (k := 8) nearEightLargeSecondFartherBlock53Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock53Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock53Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock53Head0SplitS0Split)


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
