import Erdos1052Z11NearEightLargeLateTraversal
import Erdos1052Z11NearEightLargePrefixJoins
import Erdos1052Z11NearEightLargeSecondFartherCheck036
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

theorem nearEightLargeSecondFartherBlock57Head0SplitS2 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 2).take 1 = [487300670404803166207])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock57Head0SplitS2Split)

theorem nearEightLargeSecondFartherBlock57Head0SplitS3 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 3).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS4SplitT0 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 0).take 4).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS4SplitT1 :
    (((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 4).take 5).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS4SplitTail :
    ((squareFifthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)).drop 9).all (nearEightLargeFifthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS4Split :
    nearEightLargeAtFourth nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 648147725985517666303 (extendProducts ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther) 648147725985517666303) = true := by
  exact all_of_parent_slice (i := 0) (k := 4) nearEightLargeSecondFartherBlock57Head0SplitS4SplitT0
    (all_of_parent_slice (i := 4) (k := 5) nearEightLargeSecondFartherBlock57Head0SplitS4SplitT1
    (nearEightLargeSecondFartherBlock57Head0SplitS4SplitTail))

theorem nearEightLargeSecondFartherBlock57Head0SplitS4 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  exact verified_singleton_slice
    (by decide +kernel : ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 4).take 1 = [648147725985517666303])
    (near_eight_large_fourth_of_fifths nearEightLargeSecondFartherBlock57Head0SplitS4Split)

theorem nearEightLargeSecondFartherBlock57Head0SplitS5 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 5).take 1).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS6 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 6).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitS7 :
    (((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 9).take 3).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0SplitTail :
    ((squareFourthChoices 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)).drop 12).all (nearEightLargeFourthCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 104485412229994807747 117845041088275939327 314422407899058274303 ([104485412229994807747,117845041088275939327,314422407899058274303].foldl extendProducts nearFifthBaseSecondFarther)) = true := by
  decide +kernel

theorem nearEightLargeSecondFartherBlock57Head0Split :
    nearEightLargeHeadCheck nearEightLargeMayFillGap nearEightLargeAtSixth 57541523968855453 40509232342592651263 nearFifthBaseSecondFarther (104485412229994807747, 117845041088275939327, 314422407899058274303) = true := by
  apply near_eight_large_head_of_fourths
  exact all_of_parent_slice (i := 0) (k := 1) nearEightLargeSecondFartherBlock57Head0SplitS0
    (all_of_parent_slice (i := 1) (k := 1) nearEightLargeSecondFartherBlock57Head0SplitS1
    (all_of_parent_slice (i := 2) (k := 1) nearEightLargeSecondFartherBlock57Head0SplitS2
    (all_of_parent_slice (i := 3) (k := 1) nearEightLargeSecondFartherBlock57Head0SplitS3
    (all_of_parent_slice (i := 4) (k := 1) nearEightLargeSecondFartherBlock57Head0SplitS4
    (all_of_parent_slice (i := 5) (k := 1) nearEightLargeSecondFartherBlock57Head0SplitS5
    (all_of_parent_slice (i := 6) (k := 3) nearEightLargeSecondFartherBlock57Head0SplitS6
    (all_of_parent_slice (i := 9) (k := 3) nearEightLargeSecondFartherBlock57Head0SplitS7
    (nearEightLargeSecondFartherBlock57Head0SplitTail))))))))


end OMA.Erdos1052Z11NearEightLargePrefixTraversal
