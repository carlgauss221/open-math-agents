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

theorem nearEightLargeSecondFartherBlock60Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 8).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 14).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 222800780807521697791 ([104485412229994807747,177917354031751407391,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 177917354031751407391, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock60Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock60Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock60Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock60Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock60Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock60Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 8) nearEightLargeSecondFartherBlock60Head0SplitS6
    (nearEightLargeSecondFartherBlock60Head0SplitTail)))))))

theorem nearEightLargeSecondFartherBlock60Head0 :
    ((squareSecondFartherHeads60.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads60.drop 0).take 1 = [(104485412229994807747, 177917354031751407391, 222800780807521697791)])
    nearEightLargeSecondFartherBlock60Head0Split

theorem nearEightLargeSecondFartherBlock60Head1SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 0).take 6).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 6).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 6) nearEightLargeSecondFartherBlock60Head1SplitS0SplitT0
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock60Head1SplitS0SplitT1
    (nearEightLargeSecondFartherBlock60Head1SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock60Head1SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock60Head1SplitS0Split)

theorem nearEightLargeSecondFartherBlock60Head1SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 7).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitS1SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 7).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
