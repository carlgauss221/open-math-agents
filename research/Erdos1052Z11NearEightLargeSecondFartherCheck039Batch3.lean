import Erdos1052Z11NearEightLargeSecondFartherCheck039Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck038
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

theorem nearEightLargeSecondFartherBlock61Head3SplitS2SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 8).take 2).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitS2SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitS2Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 8) nearEightLargeSecondFartherBlock61Head3SplitS2SplitT0
    (all_of_parent_slice (i := 8) (k := 2) nearEightLargeSecondFartherBlock61Head3SplitS2SplitT1
    (nearEightLargeSecondFartherBlock61Head3SplitS2SplitTail))

theorem nearEightLargeSecondFartherBlock61Head3SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock61Head3SplitS2Split)

theorem nearEightLargeSecondFartherBlock61Head3SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 10).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 202913604079687311403, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock61Head3SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock61Head3SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock61Head3SplitS2
    (all_of_parent_slice (i := 3) (k := 2) nearEightLargeSecondFartherBlock61Head3SplitS3
    (all_of_parent_slice (i := 5) (k := 5) nearEightLargeSecondFartherBlock61Head3SplitS4
    (nearEightLargeSecondFartherBlock61Head3SplitTail)))))

theorem nearEightLargeSecondFartherBlock61Head3 :
    ((squareSecondFartherHeads61.drop 8).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads61.drop 8).take 1 = [(104485412229994807747, 202913604079687311403, 222800780807521697791)])
    nearEightLargeSecondFartherBlock61Head3Split

theorem nearEightLargeSecondFartherBlock61Head4SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head4SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head4SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 7).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 314422407899058274303 ([104485412229994807747,202913604079687311403,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
