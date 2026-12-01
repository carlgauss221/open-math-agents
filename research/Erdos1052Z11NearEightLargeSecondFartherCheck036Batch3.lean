import Erdos1052Z11NearEightLargeSecondFartherCheck036Batch2
import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck035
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

theorem nearEightLargeSecondFartherBlock56Head0SplitS8 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 11).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 222800780807521697791 ([104485412229994807747,117845041088275939327,222800780807521697791].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 222800780807521697791) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS6
    (all_of_parent_slice (i := 7) (k := 4) nearEightLargeSecondFartherBlock56Head0SplitS7
    (all_of_parent_slice (i := 11) (k := 1) nearEightLargeSecondFartherBlock56Head0SplitS8
    (nearEightLargeSecondFartherBlock56Head0SplitTail)))))))))

theorem nearEightLargeSecondFartherBlock56Head0 :
    ((squareSecondFartherHeads56.drop 0).take 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact verified_singleton_slice
    (by decide +kernel : (squareSecondFartherHeads56.drop 0).take 1 = [(104485412229994807747, 117845041088275939327, 222800780807521697791)])
    nearEightLargeSecondFartherBlock56Head0Split

theorem nearEightLargeSecondFartherBlock56Tail :
    (squareSecondFartherHeads56.drop 1).all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock56 :
    squareSecondFartherHeads56.all (nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther) = true := by
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock56Head0
    (nearEightLargeSecondFartherBlock56Tail)

theorem nearEightLargeSecondFartherBlock57Head0SplitS0SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 0).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS0SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 5).take 3).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS0SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)).drop 8).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS0Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 342821937246779184127 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 342821937246779184127) = true := by
  exact all_of_parent_slice (i := 0) (k := 5) nearEightLargeSecondFartherBlock57Head0SplitS0SplitT0
    (all_of_parent_slice (i := 5) (k := 3) nearEightLargeSecondFartherBlock57Head0SplitS0SplitT1
    (nearEightLargeSecondFartherBlock57Head0SplitS0SplitTail))

theorem nearEightLargeSecondFartherBlock57Head0SplitS0 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 0).take 1 = [342821937246779184127])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock57Head0SplitS0Split)

theorem nearEightLargeSecondFartherBlock57Head0SplitS1SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 383634630657928331263 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 383634630657928331263)) = true := by
  decide +kernel


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
