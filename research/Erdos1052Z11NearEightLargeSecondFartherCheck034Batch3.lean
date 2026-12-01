import Erdos1052Z11NearEightLargeSecondFartherCheck034Batch2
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

theorem nearEightLargeSecondFartherBlock53Head0SplitS3SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 11).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0SplitS3Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 648147725985517666303 (extendProducts ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock53Head0SplitS3SplitT0
    (all_of_parent_slice (i := 4) (k := 7) nearEightLargeSecondFartherBlock53Head0SplitS3SplitT1
    (nearEightLargeSecondFartherBlock53Head0SplitS3SplitTail))

theorem nearEightLargeSecondFartherBlock53Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock53Head0SplitS3Split)

theorem nearEightLargeSecondFartherBlock53Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 13).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 383634630657928331263 ([81018465710462545231,222800780807521697791,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (81018465710462545231, 222800780807521697791, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock53Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock53Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock53Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock53Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock53Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 8) nearEightLargeSecondFartherBlock53Head0SplitS5
    (nearEightLargeSecondFartherBlock53Head0SplitTail))))))

theorem nearEightLargeSecondFartherBlock53Head0 :
    ((squareSecondFartherHeads53.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads53.drop 0).take 1 = [(81018465710462545231, 222800780807521697791, 383634630657928331263)])
    nearEightLargeSecondFartherBlock53Head0Split

theorem nearEightLargeSecondFartherBlock53Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock53Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 81018465710462545231 222800780807521697791 487300670404803166207 ([81018465710462545231,222800780807521697791,487300670404803166207].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
