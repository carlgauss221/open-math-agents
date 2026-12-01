import Erdos1052Z11NearEightLargeSecondFartherCheck039Batch0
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

theorem nearEightLargeSecondFartherBlock60Head1SplitS1SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 10).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitS1Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263) = true := by
  exact all_of_parent_slice (i := 0) (k := 7) nearEightLargeSecondFartherBlock60Head1SplitS1SplitT0
    (all_of_parent_slice (i := 7) (k := 3) nearEightLargeSecondFartherBlock60Head1SplitS1SplitT1
    (nearEightLargeSecondFartherBlock60Head1SplitS1SplitTail))

theorem nearEightLargeSecondFartherBlock60Head1SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 1 = [383634630657928331263])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock60Head1SplitS1Split)

theorem nearEightLargeSecondFartherBlock60Head1SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 2).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 314422407899058274303 ([104485412229994807747,177917354031751407391,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60Head1Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 177917354031751407391, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock60Head1SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock60Head1SplitS1
    (all_of_parent_slice (i := 2) (k := 2) nearEightLargeSecondFartherBlock60Head1SplitS2
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock60Head1SplitS3
    (nearEightLargeSecondFartherBlock60Head1SplitTail))))

theorem nearEightLargeSecondFartherBlock60Head1 :
    ((squareSecondFartherHeads60.drop 1).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads60.drop 1).take 1 = [(104485412229994807747, 177917354031751407391, 314422407899058274303)])
    nearEightLargeSecondFartherBlock60Head1Split

theorem nearEightLargeSecondFartherBlock60Tail :
    (squareSecondFartherHeads60.drop 2).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock60 :
    squareSecondFartherHeads60.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock60Head0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock60Head1
    (nearEightLargeSecondFartherBlock60Tail))

theorem nearEightLargeSecondFartherBlock61Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 342821937246779184127 ([104485412229994807747,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 342821937246779184127 ([104485412229994807747,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock61Head0SplitS1 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 342821937246779184127 ([104485412229994807747,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)).drop 1).take 5).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 177917354031751407391 342821937246779184127 ([104485412229994807747,177917354031751407391,342821937246779184127].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
