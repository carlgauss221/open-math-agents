import Erdos1052Z11NearEightLargeSecondFartherCheck039Batch1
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

theorem nearEightLargeSecondFartherBlock61Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 342821937246779184127 ([104485412229994807747,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 342821937246779184127 ([104485412229994807747,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 177917354031751407391, 342821937246779184127) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock61Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeSecondFartherBlock61Head0SplitS1
    (nearEightLargeSecondFartherBlock61Head0SplitTail))

theorem nearEightLargeSecondFartherBlock61Head0 :
    ((squareSecondFartherHeads61.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads61.drop 0).take 1 = [(104485412229994807747, 177917354031751407391, 342821937246779184127)])
    nearEightLargeSecondFartherBlock61Head0Split

theorem nearEightLargeSecondFartherBlock61Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 383634630657928331263 ([104485412229994807747,177917354031751407391,383634630657928331263].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 177917354031751407391, 383634630657928331263) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock61Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 5) nearEightLargeSecondFartherBlock61Head1SplitS1
    (nearEightLargeSecondFartherBlock61Head1SplitTail))

theorem nearEightLargeSecondFartherBlock61Head1 :
    ((squareSecondFartherHeads61.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads61.drop 1).take 1 = [(104485412229994807747, 177917354031751407391, 383634630657928331263)])
    nearEightLargeSecondFartherBlock61Head1Split

theorem nearEightLargeSecondFartherBlock61Head2 :
    ((squareSecondFartherHeads61.drop 2).take 6).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head3SplitS2SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 202913604079687311403 222800780807521697791 383634630657928331263 (extendProducts ([104485412229994807747,202913604079687311403,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
